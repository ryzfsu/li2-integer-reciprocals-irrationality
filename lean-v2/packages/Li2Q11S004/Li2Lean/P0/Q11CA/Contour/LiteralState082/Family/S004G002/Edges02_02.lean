/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P02U : Rat := ((372019754707565024261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082P02LogArgument : Rat := ((153336148627237985994710767145469518596121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082P02AtanArgument : Rat := ((372019754707565024261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082P02U_exact : q11EdgeS004G002082X - pinnedEdge 2 = q11EdgeS004G002082P02U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (16 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (372019754707565024261 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 2) = N3.frac (372019754707565024261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P02U = N3.frac (372019754707565024261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (372019754707565024261 : Int) * 214242149019432445000 = (372019754707565024261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 2) = q11EdgeS004G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P02LogArgument_exact : q11EdgeS004G002082P02U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P02LogArgument := by
  have hBridge1 : q11EdgeS004G002082P02U = N3.frac (372019754707565024261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (372019754707565024261 : Int) * (372019754707565024261 : Int) * (45899698416464698554626229918678025000000 : Int) = (138398697892676849029810767145469518596121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082P02U * q11EdgeS004G002082P02U) = N3.frac (138398697892676849029810767145469518596121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02U ^ 2) = (q11EdgeS004G002082P02U * q11EdgeS004G002082P02U) := pow_two q11EdgeS004G002082P02U
  have hBridge8 : (q11EdgeS004G002082P02U ^ 2) = N3.frac (138398697892676849029810767145469518596121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((138398697892676849029810767145469518596121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P02U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P02LogArgument = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 = (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P02U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P02AtanArgument_exact : q11EdgeS004G002082P02U / q11EdgeS004G002082Y = q11EdgeS004G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P02U = N3.frac (372019754707565024261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (372019754707565024261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (372019754707565024261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P02U / q11EdgeS004G002082Y) = N3.frac (372019754707565024261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P02AtanArgument = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372019754707565024261 : Int) * 122218864070000000000 = (372019754707565024261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P02U / q11EdgeS004G002082Y) = q11EdgeS004G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P02LogK : Int := 2
def q11EdgeS004G002082P02LogDown : Rat := ((918278791531 : Rat) / 1099511627776)
def q11EdgeS004G002082P02LogUp : Rat := ((229569697883 : Rat) / 274877906944)
def q11EdgeS004G002082P02LogY : Rat := ((-181232836245 : Rat) / 2017790419307)
theorem q11EdgeS004G002082P02LogK_exact : logRed q11EdgeS004G002082P02LogArgument = q11EdgeS004G002082P02LogK := by
  have hBridge1 : q11EdgeS004G002082P02LogArgument = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16561083194287657087289356115831531690281 : Int) * 153336148627237985994710767145469518596121 + (-55325259243891495689620242993646369104052 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P02LogArgument.num = (153336148627237985994710767145469518596121 : Int) ∧ q11EdgeS004G002082P02LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (16561083194287657087289356115831531690281) (-55325259243891495689620242993646369104052) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 153336148627237985994710767145469518596121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (153336148627237985994710767145469518596121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 153336148627237985994710767145469518596121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153336148627237985994710767145469518596121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P02LogArgument / pow2z (1 : Int)) = N3.frac (153336148627237985994710767145469518596121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (91799396832929397109252459837356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91799396832929397109252459837356049999999 rfl
  have hInt41 : (4 : Int) * 91799396832929397109252459837356050000000 < (153336148627237985994710767145469518596121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92810858549996369547122462086984355788362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 153336148627237985994710767145469518596121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G002082P02LogDown_exact : rdn (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK) = q11EdgeS004G002082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogArgument = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153336148627237985994710767145469518596121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK) = N3.frac (153336148627237985994710767145469518596121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (918278791531 : Int) * 183598793665858794218504919674712100000000 ≤ (153336148627237985994710767145469518596121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2874863726818913956038567068877929456896 rfl
  have hInt18 : (153336148627237985994710767145469518596121 : Int) * 1099511627776 < ((918278791531 : Int)+1) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180723929939039880262466352605834170543103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK)) = N3.frac (918278791531) 1099511627776 := root129_rdn_cert (918278791531 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P02LogDown = N3.frac (918278791531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (918278791531 : Int) * 1099511627776 = (918278791531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK)) = q11EdgeS004G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P02LogUp_exact : rup (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK) = q11EdgeS004G002082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogArgument = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153336148627237985994710767145469518596121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (153336148627237985994710767145469518596121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK) = N3.frac (153336148627237985994710767145469518596121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((918278791532 : Int)-1) * 183598793665858794218504919674712100000000 < (153336148627237985994710767145469518596121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2874863726818913956038567068877929456895 rfl
  have hInt18 : (153336148627237985994710767145469518596121 : Int) * 1099511627776 ≤ (918278791532 : Int) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180723929939039880262466352605834170543104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK)) = N3.frac (918278791532) 1099511627776 := root129_rup_cert (918278791532 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P02LogUp = N3.frac (229569697883) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (918278791532 : Int) * 274877906944 = (229569697883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P02LogArgument / pow2z q11EdgeS004G002082P02LogK)) = q11EdgeS004G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P02LogY_exact : logCoordinate q11EdgeS004G002082P02LogDown = q11EdgeS004G002082P02LogY := by
  have hBridge1 : q11EdgeS004G002082P02LogDown = N3.frac (918278791531) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((918278791531 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-181232836245 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P02LogDown - (1 : Rat)) = N3.frac (-181232836245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((918278791531 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2017790419307 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P02LogDown + (1 : Rat)) = N3.frac (2017790419307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-181232836245 : Int) * 1099511627776 * (2017790419307 : Int) = (-181232836245 : Int) * 1099511627776 * (2017790419307 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P02LogDown - (1 : Rat)) / (q11EdgeS004G002082P02LogDown + (1 : Rat))) = N3.frac (-181232836245) (2017790419307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P02LogDown = ((q11EdgeS004G002082P02LogDown - (1 : Rat)) / (q11EdgeS004G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P02LogDown = N3.frac (-181232836245) (2017790419307) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt23 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-181232836245 : Int) * 2017790419307 = (-181232836245 : Int) * 2017790419307 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P02LogDown = q11EdgeS004G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P02LogH0 : Rat := ((86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148 : Rat) / 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173)
def q11EdgeS004G002082P02LogH1 : Rat := ((21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797 : Rat) / 63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231)
def q11EdgeS004G002082P02LogH2 : Rat := ((5227067559965942719521798904941854553388553489255955099925496648043721694048 : Rat) / 25984661474806182334106201373840520605828827070382115097382833369182049525865)
def q11EdgeS004G002082P02LogH3 : Rat := ((183497958299806742794570855450941130901807548386311 : Rat) / 1276423959553555521655390496274813016694808797334077)
def q11EdgeS004G002082P02LogH4 : Rat := ((45081868007118970533262964 : Rat) / 403076339448464768957664651)
def q11EdgeS004G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P02LogP1 : Rat := ((32845340933406985700025 : Rat) / 4071478176247118878360249)
def q11EdgeS004G002082P02LogP2 : Rat := ((1078816421031740478633519220606674839285000625 : Rat) / 16576934539656565216303772678893675541491023342001)
def q11EdgeS004G002082P02LogP3 : Rat := ((35434093153345450491406608793875465567216727445897043474848187515625 : Rat) / 67492627207288785283392730841144209365789161221771727525669697062810518249)
def q11EdgeS004G002082P02LogP4 : Rat := ((1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625 : Rat) / 274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001)
def q11EdgeS004G002082P02LogP5 : Rat := ((38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625 : Rat) / 1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249)
def q11EdgeS004G002082P02LogP6 : Rat := ((1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625 : Rat) / 4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001)
theorem q11EdgeS004G002082P02LogH6_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 6 0 = q11EdgeS004G002082P02LogH6 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P02LogH5_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 5 1 = q11EdgeS004G002082P02LogH5 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4071478176247118878360249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH6)) = q11EdgeS004G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 5 0 q11EdgeS004G002082P02LogH6 q11EdgeS004G002082P02LogH5 q11EdgeS004G002082P02LogH6_exact hBridge32
theorem q11EdgeS004G002082P02LogH4_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 4 2 = q11EdgeS004G002082P02LogH4 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH4 = N3.frac (45081868007118970533262964) (403076339448464768957664651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44786259938718307661962739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (1 : Int) * (44786259938718307661962739 : Int) = (32845340933406985700025 : Int) * 4071478176247118878360249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH5) = N3.frac (32845340933406985700025) (44786259938718307661962739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44786259938718307661962739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403076339448464768957664651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44786259938718307661962739 + (32845340933406985700025 : Int) * 9) * (403076339448464768957664651 : Int) = (45081868007118970533262964 : Int) * 9 * 44786259938718307661962739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH5)) = N3.frac (45081868007118970533262964) (403076339448464768957664651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403076339448464768957664651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403076339448464768957664651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45081868007118970533262964 : Int) * 403076339448464768957664651 = (45081868007118970533262964 : Int) * 403076339448464768957664651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH5)) = q11EdgeS004G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 4 1 q11EdgeS004G002082P02LogH5 q11EdgeS004G002082P02LogH4 q11EdgeS004G002082P02LogH5_exact hBridge32
theorem q11EdgeS004G002082P02LogH3_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 3 3 = q11EdgeS004G002082P02LogH3 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH3 = N3.frac (183497958299806742794570855450941130901807548386311) (1276423959553555521655390496274813016694808797334077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH4 = N3.frac (45081868007118970533262964) (403076339448464768957664651) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403076339448464768957664651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182346279936222217379341499467830430956401256762011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (45081868007118970533262964 : Int) * (182346279936222217379341499467830430956401256762011 : Int) = (164525480512075059318479426158671420772327374900 : Int) * 4071478176247118878360249 * 403076339448464768957664651 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH4) = N3.frac (164525480512075059318479426158671420772327374900) (182346279936222217379341499467830430956401256762011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182346279936222217379341499467830430956401256762011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1276423959553555521655390496274813016694808797334077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182346279936222217379341499467830430956401256762011 + (164525480512075059318479426158671420772327374900 : Int) * 7) * (1276423959553555521655390496274813016694808797334077 : Int) = (183497958299806742794570855450941130901807548386311 : Int) * 7 * 182346279936222217379341499467830430956401256762011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH4)) = N3.frac (183497958299806742794570855450941130901807548386311) (1276423959553555521655390496274813016694808797334077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1276423959553555521655390496274813016694808797334077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1276423959553555521655390496274813016694808797334077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183497958299806742794570855450941130901807548386311 : Int) * 1276423959553555521655390496274813016694808797334077 = (183497958299806742794570855450941130901807548386311 : Int) * 1276423959553555521655390496274813016694808797334077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH4)) = q11EdgeS004G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 3 2 q11EdgeS004G002082P02LogH4 q11EdgeS004G002082P02LogH3 q11EdgeS004G002082P02LogH4_exact hBridge32
theorem q11EdgeS004G002082P02LogH2_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 2 4 = q11EdgeS004G002082P02LogH2 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH2 = N3.frac (5227067559965942719521798904941854553388553489255955099925496648043721694048) (25984661474806182334106201373840520605828827070382115097382833369182049525865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH3 = N3.frac (183497958299806742794570855450941130901807548386311) (1276423959553555521655390496274813016694808797334077) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1276423959553555521655390496274813016694808797334077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5196932294961236466821240274768104121165765414076423019476566673836409905173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (183497958299806742794570855450941130901807548386311 : Int) * (5196932294961236466821240274768104121165765414076423019476566673836409905173 : Int) = (6027053000941250540111726034750086444557615035906416089785994841462357775 : Int) * 4071478176247118878360249 * 1276423959553555521655390496274813016694808797334077 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH3) = N3.frac (6027053000941250540111726034750086444557615035906416089785994841462357775) (5196932294961236466821240274768104121165765414076423019476566673836409905173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5196932294961236466821240274768104121165765414076423019476566673836409905173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25984661474806182334106201373840520605828827070382115097382833369182049525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5196932294961236466821240274768104121165765414076423019476566673836409905173 + (6027053000941250540111726034750086444557615035906416089785994841462357775 : Int) * 5) * (25984661474806182334106201373840520605828827070382115097382833369182049525865 : Int) = (5227067559965942719521798904941854553388553489255955099925496648043721694048 : Int) * 5 * 5196932294961236466821240274768104121165765414076423019476566673836409905173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH3)) = N3.frac (5227067559965942719521798904941854553388553489255955099925496648043721694048) (25984661474806182334106201373840520605828827070382115097382833369182049525865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25984661474806182334106201373840520605828827070382115097382833369182049525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25984661474806182334106201373840520605828827070382115097382833369182049525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5227067559965942719521798904941854553388553489255955099925496648043721694048 : Int) * 25984661474806182334106201373840520605828827070382115097382833369182049525865 = (5227067559965942719521798904941854553388553489255955099925496648043721694048 : Int) * 25984661474806182334106201373840520605828827070382115097382833369182049525865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH3)) = q11EdgeS004G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 2 3 q11EdgeS004G002082P02LogH3 q11EdgeS004G002082P02LogH2 q11EdgeS004G002082P02LogH3_exact hBridge32
theorem q11EdgeS004G002082P02LogH1_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 1 5 = q11EdgeS004G002082P02LogH1 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH1 = N3.frac (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797) (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH2 = N3.frac (5227067559965942719521798904941854553388553489255955099925496648043721694048) (25984661474806182334106201373840520605828827070382115097382833369182049525865) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25984661474806182334106201373840520605828827070382115097382833369182049525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (5227067559965942719521798904941854553388553489255955099925496648043721694048 : Int) * (21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077 : Int) = (34336963217806630448282677524228980581584105776330234387048002301417578721964948397448480831190240 : Int) * 4071478176247118878360249 * 25984661474806182334106201373840520605828827070382115097382833369182049525865 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH2) = N3.frac (34336963217806630448282677524228980581584105776330234387048002301417578721964948397448480831190240) (21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077 + (34336963217806630448282677524228980581584105776330234387048002301417578721964948397448480831190240 : Int) * 3) * (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 : Int) = (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797 : Int) * 3 * 21159196422368529120283003343471618989427064150102354262626481043415891743176158243445330987822668077 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH2)) = N3.frac (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797) (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797 : Int) * 63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 = (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797 : Int) * 63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH2)) = q11EdgeS004G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 1 4 q11EdgeS004G002082P02LogH2 q11EdgeS004G002082P02LogH1 q11EdgeS004G002082P02LogH2_exact hBridge32
theorem q11EdgeS004G002082P02LogH0_exact : hsum (q11EdgeS004G002082P02LogY ^ 2) 0 6 = q11EdgeS004G002082P02LogH0 := by
  have hBridge1 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt2 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge6 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge8 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P02LogH0 = N3.frac (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148) (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P02LogH1 = N3.frac (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797) (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231) := rfl
  have hInt19 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32845340933406985700025 : Int) * (21262207312021949011627851376044305931171816467431344965787625050320144479342053088637676430316238797 : Int) * (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) = (232788149386713279731006362093696878393252798479499812455192044731554920826131426357258105163458399469762825059974036289975 : Int) * 4071478176247118878360249 * 63477589267105587360849010030414856968281192450307062787879443130247675229528474730335992963468004231 := rfl
  have hBridge23 : ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH1) = N3.frac (232788149386713279731006362093696878393252798479499812455192044731554920826131426357258105163458399469762825059974036289975) (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 + (232788149386713279731006362093696878393252798479499812455192044731554920826131426357258105163458399469762825059974036289975 : Int) * 1) * (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) = (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148 : Int) * 1 * 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH1)) = N3.frac (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148) (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148 : Int) * 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 = (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148 : Int) * 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P02LogY ^ 2) * q11EdgeS004G002082P02LogH1)) = q11EdgeS004G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 0 5 q11EdgeS004G002082P02LogH1 q11EdgeS004G002082P02LogH0 q11EdgeS004G002082P02LogH1_exact hBridge32
theorem q11EdgeS004G002082P02LogP0_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P02LogP0 := by
  have hBridge1 : q11EdgeS004G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P02LogP1_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P02LogP1 := by
  have hBridge1 : q11EdgeS004G002082P02LogP1 = N3.frac (32845340933406985700025) (4071478176247118878360249) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32845340933406985700025 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 1 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP0 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32845340933406985700025 : Int) * 4071478176247118878360249 = (32845340933406985700025 : Int) * 4071478176247118878360249 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP0 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 0 q11EdgeS004G002082P02LogP0 q11EdgeS004G002082P02LogP1 q11EdgeS004G002082P02LogP0_exact hBridge19
theorem q11EdgeS004G002082P02LogP2_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P02LogP2 := by
  have hBridge1 : q11EdgeS004G002082P02LogP2 = N3.frac (1078816421031740478633519220606674839285000625) (16576934539656565216303772678893675541491023342001) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP1 = N3.frac (32845340933406985700025) (4071478176247118878360249) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16576934539656565216303772678893675541491023342001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32845340933406985700025 : Int) * (32845340933406985700025 : Int) * (16576934539656565216303772678893675541491023342001 : Int) = (1078816421031740478633519220606674839285000625 : Int) * 4071478176247118878360249 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP1 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (1078816421031740478633519220606674839285000625) (16576934539656565216303772678893675541491023342001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16576934539656565216303772678893675541491023342001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16576934539656565216303772678893675541491023342001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1078816421031740478633519220606674839285000625 : Int) * 16576934539656565216303772678893675541491023342001 = (1078816421031740478633519220606674839285000625 : Int) * 16576934539656565216303772678893675541491023342001 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP1 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 1 q11EdgeS004G002082P02LogP1 q11EdgeS004G002082P02LogP2 q11EdgeS004G002082P02LogP1_exact hBridge19
theorem q11EdgeS004G002082P02LogP3_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P02LogP3 := by
  have hBridge1 : q11EdgeS004G002082P02LogP3 = N3.frac (35434093153345450491406608793875465567216727445897043474848187515625) (67492627207288785283392730841144209365789161221771727525669697062810518249) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP2 = N3.frac (1078816421031740478633519220606674839285000625) (16576934539656565216303772678893675541491023342001) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (16576934539656565216303772678893675541491023342001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67492627207288785283392730841144209365789161221771727525669697062810518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1078816421031740478633519220606674839285000625 : Int) * (32845340933406985700025 : Int) * (67492627207288785283392730841144209365789161221771727525669697062810518249 : Int) = (35434093153345450491406608793875465567216727445897043474848187515625 : Int) * 16576934539656565216303772678893675541491023342001 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP2 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (35434093153345450491406608793875465567216727445897043474848187515625) (67492627207288785283392730841144209365789161221771727525669697062810518249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67492627207288785283392730841144209365789161221771727525669697062810518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67492627207288785283392730841144209365789161221771727525669697062810518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35434093153345450491406608793875465567216727445897043474848187515625 : Int) * 67492627207288785283392730841144209365789161221771727525669697062810518249 = (35434093153345450491406608793875465567216727445897043474848187515625 : Int) * 67492627207288785283392730841144209365789161221771727525669697062810518249 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP2 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 2 q11EdgeS004G002082P02LogP2 q11EdgeS004G002082P02LogP3 q11EdgeS004G002082P02LogP2_exact hBridge19
theorem q11EdgeS004G002082P02LogP4_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P02LogP4 := by
  have hBridge1 : q11EdgeS004G002082P02LogP4 = N3.frac (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625) (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP3 = N3.frac (35434093153345450491406608793875465567216727445897043474848187515625) (67492627207288785283392730841144209365789161221771727525669697062810518249) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (67492627207288785283392730841144209365789161221771727525669697062810518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35434093153345450491406608793875465567216727445897043474848187515625 : Int) * (32845340933406985700025 : Int) * (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 : Int) = (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625 : Int) * 67492627207288785283392730841144209365789161221771727525669697062810518249 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP3 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625) (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625 : Int) * 274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 = (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625 : Int) * 274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP3 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 3 q11EdgeS004G002082P02LogP3 q11EdgeS004G002082P02LogP4 q11EdgeS004G002082P02LogP3_exact hBridge19
theorem q11EdgeS004G002082P02LogP5_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P02LogP5 := by
  have hBridge1 : q11EdgeS004G002082P02LogP5 = N3.frac (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625) (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP4 = N3.frac (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625) (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1163844870287733540121487810403089687826222368147573188458569767920506337654774106250390625 : Int) * (32845340933406985700025 : Int) * (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 : Int) = (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625 : Int) * 274794758732058819743935108356774272589961872079251354060084169395011581080209847317471831010684001 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP4 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625) (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625 : Int) * 1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 = (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625 : Int) * 1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP4 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 4 q11EdgeS004G002082P02LogP4 q11EdgeS004G002082P02LogP5 q11EdgeS004G002082P02LogP4_exact hBridge19
theorem q11EdgeS004G002082P02LogP6_exact : (q11EdgeS004G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P02LogP6 := by
  have hBridge1 : q11EdgeS004G002082P02LogP6 = N3.frac (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625) (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001) := rfl
  have hBridge2 : q11EdgeS004G002082P02LogP5 = N3.frac (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625) (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249) := rfl
  have hBridge3 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hInt4 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge8 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge10 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge9.trans hBridge8
  have hInt11 : (1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38226881558197438152403859929890160093290219273300494862543438109525449369965700235277323598967512081445322265625 : Int) * (32845340933406985700025 : Int) * (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 : Int) = (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625 : Int) * 1118820863124669888692891317238392621644172119634892737291346984564863741210577361507309716000969398866099921989438778676249 * 4071478176247118878360249 := rfl
  have hBridge15 : (q11EdgeS004G002082P02LogP5 * (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625) (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625 : Int) * 4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 = (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625 : Int) * 4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 := rfl
  have hBridge19 : (q11EdgeS004G002082P02LogP5 * (q11EdgeS004G002082P02LogY ^ 2)) = q11EdgeS004G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02LogY ^ 2) 5 q11EdgeS004G002082P02LogP5 q11EdgeS004G002082P02LogP6 q11EdgeS004G002082P02LogP5_exact hBridge19
def q11EdgeS004G002082P02LogPositive : QI := ⟨((1326202354241 : Rat) / 1099511627776), ((1326202354243 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P02LogPositive_exact : logPos q11EdgeS004G002082P02LogArgument q11EdgeS004G002082P02LogK = q11EdgeS004G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P02LogArgument q11EdgeS004G002082P02LogK q11EdgeS004G002082P02LogDown q11EdgeS004G002082P02LogUp q11EdgeS004G002082P02LogY q11EdgeS004G002082P02LogH0 q11EdgeS004G002082P02LogP6 q11EdgeS004G002082P02LogPositive
    q11EdgeS004G002082P02LogDown_exact q11EdgeS004G002082P02LogUp_exact q11EdgeS004G002082P02LogY_exact q11EdgeS004G002082P02LogH0_exact q11EdgeS004G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02LogDown = N3.frac (918278791531) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P02LogUp = N3.frac (229569697883) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G002082P02LogY = N3.frac (-181232836245) (2017790419307) := rfl
  have hBridge7 : q11EdgeS004G002082P02LogH0 = N3.frac (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148) (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173) := rfl
  have hBridge8 : q11EdgeS004G002082P02LogP6 = N3.frac (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625) (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (918278791531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918278791530 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2017790419307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017790419306 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-181232836245 : Int) * 1 < (0 : Int) * 2017790419307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181232836244 rfl
  have hBridge16 : q11EdgeS004G002082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082P02LogY) = N3.frac (181232836245) (2017790419307) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-181232836245) (2017790419307))
  have hInt18 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-181232836245 : Int) * (86381994609986294709083637789449928744994506010366240583888909856226062994040588262420106237238102112159456818246759994361148 : Int) * (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) = (-15655253883668118790705664841504272724868507671201373152216211985244984568300012343446652201088876081167583460869463782059871058874209260 : Int) * 2017790419307 * 86149206460599581429352631427356231866601253211886740771433717811494508073214456836062848132074643712689693993186785958071173 := rfl
  have hBridge22 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0) = N3.frac (-15655253883668118790705664841504272724868507671201373152216211985244984568300012343446652201088876081167583460869463782059871058874209260) (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15655253883668118790705664841504272724868507671201373152216211985244984568300012343446652201088876081167583460869463782059871058874209260 : Int) * (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) = (-31310507767336237581411329683008545449737015342402746304432423970489969136600024686893304402177752162335166921738927564119742117748418520 : Int) * 1 * 173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) = N3.frac (-31310507767336237581411329683008545449737015342402746304432423970489969136600024686893304402177752162335166921738927564119742117748418520) (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9191549346333725927719673800217522142925291213218632861846151075906713367002794115022976677091543396942028994839566947481140105435128605114398073853991026401307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181232836245 : Int) * (1255574957599962931193622140046037513076146731972809297114284144923159536707528952376150193132348149850802318484208780624162109619140625 : Int) * (9191549346333725927719673800217522142925291213218632861846151075906713367002794115022976677091543396942028994839566947481140105435128605114398073853991026401307 : Int) = (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 2017790419307 * 4555254727342058375798870258609979539967291070009126900980368426115388478403400453530021810385960952049470001255060799798473242674762308707962026001 := rfl
  have hBridge32 : ((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) = N3.frac (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125) (9191549346333725927719673800217522142925291213218632861846151075906713367002794115022976677091543396942028994839566947481140105435128605114398073853991026401307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2017790419307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-181232836245 : Int) * (-181232836245 : Int) * (4071478176247118878360249 : Int) = (32845340933406985700025 : Int) * 2017790419307 * 2017790419307 := rfl
  have hBridge37 : (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) = N3.frac (32845340933406985700025) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082P02LogY ^ 2) = (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogY) := pow_two q11EdgeS004G002082P02LogY
  have hBridge39 : (q11EdgeS004G002082P02LogY ^ 2) = N3.frac (32845340933406985700025) (4071478176247118878360249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4071478176247118878360249 - (32845340933406985700025 : Int) * 1) * (4071478176247118878360249 : Int) = (4038632835313711892660224 : Int) * 1 * 4071478176247118878360249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2)) = N3.frac (4038632835313711892660224) (4071478176247118878360249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9191549346333725927719673800217522142925291213218632861846151075906713367002794115022976677091543396942028994839566947481140105435128605114398073853991026401307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4071478176247118878360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9117399477682129471645381420498788919113936794026430892522553785048381295013668058927174332011837789391379834041548862282310549618573874392304618921421262815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4038632835313711892660224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 4071478176247118878360249 * (9117399477682129471645381420498788919113936794026430892522553785048381295013668058927174332011837789391379834041548862282310549618573874392304618921421262815232 : Int) = (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 9191549346333725927719673800217522142925291213218632861846151075906713367002794115022976677091543396942028994839566947481140105435128605114398073853991026401307 * (4038632835313711892660224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))) = N3.frac (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125) (9117399477682129471645381420498788919113936794026430892522553785048381295013668058927174332011837789391379834041548862282310549618573874392304618921421262815232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9117399477682129471645381420498788919113936794026430892522553785048381295013668058927174332011837789391379834041548862282310549618573874392304618921421262815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * (4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 : Int) = (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 1 * 9117399477682129471645381420498788919113936794026430892522553785048381295013668058927174332011837789391379834041548862282310549618573874392304618921421262815232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2)))) = N3.frac (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125) (4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G002082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((229569697883 : Int) * 1099511627776 - (918278791531 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (918278791531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (918278791531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (918278791531 : Int) = (1 : Int) * 1099511627776 * (918278791531 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) / q11EdgeS004G002082P02LogDown) = N3.frac (1) (918278791531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31310507767336237581411329683008545449737015342402746304432423970489969136600024686893304402177752162335166921738927564119742117748418520 : Int) * 4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 - (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111) * (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) = (-63225822379772095575368909476717938274594462013232432596591152980313449988548325444500189113553381015991657939199460794148447316085066557637946324752721254864865 : Int) * 173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 * 4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) = N3.frac (-63225822379772095575368909476717938274594462013232432596591152980313449988548325444500189113553381015991657939199460794148447316085066557637946324752721254864865) (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-63225822379772095575368909476717938274594462013232432596591152980313449988548325444500189113553381015991657939199460794148447316085066557637946324752721254864865 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) * (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Int) = (201888588787924065767672591637917277273391649533342537667624477211737265208365646902356464821023356109207888082361456238021830583591767464323450724938361299127625285144959842219 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogK : Rat) * L2.lo)) = N3.frac (201888588787924065767672591637917277273391649533342537667624477211737265208365646902356464821023356109207888082361456238021830583591767464323450724938361299127625285144959842219) (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31310507767336237581411329683008545449737015342402746304432423970489969136600024686893304402177752162335166921738927564119742117748418520 : Int) * 4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 + (227551410684036900127083923695369973368456346891220053136526609487258820424125661084583231595479975854239177767714946557249900502939452208251953125 : Int) * 173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111) * (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) = (-63225822379737052658123567794098367350345375037333690319169905092130424890687287586154873761746355198325954022917907960772219214315250072960493649112650454083615 : Int) * 173831043427098542786962136565368957008568858007384627177784854110413417829379095514573506891423557052850768879289884039508091888619337111 * 4558699738841064735822690710249394459556968397013215446261276892524190647506834029463587166005918894695689917020774431141155274809286937196152309460710631407616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) = N3.frac (-63225822379737052658123567794098367350345375037333690319169905092130424890687287586154873761746355198325954022917907960772219214315250072960493649112650454083615) (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (918278791531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-63225822379737052658123567794098367350345375037333690319169905092130424890687287586154873761746355198325954022917907960772219214315250072960493649112650454083615 : Int) * 918278791531 + (1 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) * (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) = (-63225822379354794151090508465361466705615239773832668501874143325616894662909568903215089301857124604540766285099804052468856847004750424146934390240359063693343 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 * 918278791531 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) / q11EdgeS004G002082P02LogDown)) = N3.frac (-63225822379354794151090508465361466705615239773832668501874143325616894662909568903215089301857124604540766285099804052468856847004750424146934390240359063693343) (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-63225822379354794151090508465361466705615239773832668501874143325616894662909568903215089301857124604540766285099804052468856847004750424146934390240359063693343 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432) * (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Int) = (201888588788123050593274379572763199523326759915793676565276522837345990996655190618183369676471272546351349346811800443621961960002020701040078726548636748641885317635189180501 : Int) * 351019879890761984658347184689203373385886566570017589362118320724362679858026220268696211782455754891568123610599631197868956160315094164103727828474718618386432 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) / q11EdgeS004G002082P02LogDown)) + ((q11EdgeS004G002082P02LogK : Rat) * L2.hi)) = N3.frac (201888588788123050593274379572763199523326759915793676565276522837345990996655190618183369676471272546351349346811800443621961960002020701040078726548636748641885317635189180501) (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1326202354241 : Int) * 167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 ≤ (201888588787924065767672591637917277273391649533342537667624477211737265208365646902356464821023356109207888082361456238021830583591767464323450724938361299127625285144959842219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62591130138820043682737060142366827456070680126702619753091926939376475218377551832727390704825258750643365428656842477944879743629967271767178223044852183110948240364817874944 rfl
  have hInt115 : (201888588787924065767672591637917277273391649533342537667624477211737265208365646902356464821023356109207888082361456238021830583591767464323450724938361299127625285144959842219 : Int) * 1099511627776 < ((1326202354241 : Int)+1) * 167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104788191861093164638999840515860794283262742805930584402886428813741410303523683875841283278965975690907902009563959446698139055348406334010432473974113832889051759635182125055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogK : Rat) * L2.lo))) = N3.frac (1326202354241) 1099511627776 := root129_rdn_cert (1326202354241 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1326202354243 : Int)-1) * 167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 < (201888588788123050593274379572763199523326759915793676565276522837345990996655190618183369676471272546351349346811800443621961960002020701040078726548636748641885317635189180501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113997937639052166379397564266228732699826891336540365866383933537723559485628047593575300112267506819693257413326105189590764823323897362365476189180043014581654790357989195775 rfl
  have hInt119 : (201888588788123050593274379572763199523326759915793676565276522837345990996655190618183369676471272546351349346811800443621961960002020701040078726548636748641885317635189180501 : Int) * 1099511627776 ≤ (1326202354243 : Int) * 167379321999913208321736900658227621739333422932633204155978355753117885521901235708568673983791234441551267438220801924643018798978373605777610697018966016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53381384360861041942339336391998889039506531596092838289594422215394326036273188114993373871523727621858010024894696735052253975654476243412134507838923001418345209642010804224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) / q11EdgeS004G002082P02LogDown)) + ((q11EdgeS004G002082P02LogK : Rat) * L2.hi))) = N3.frac (1326202354243) 1099511627776 := root129_rup_cert (1326202354243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082P02LogPositive.lo = N3.frac (1326202354241) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G002082P02LogPositive.hi = N3.frac (1326202354243) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1326202354241 : Int) * 1099511627776 = (1326202354241 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogK : Rat) * L2.lo))) = q11EdgeS004G002082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1326202354243 : Int) * 1099511627776 = (1326202354243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082P02LogY * q11EdgeS004G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P02LogY) * q11EdgeS004G002082P02LogP6) / ((1 : Rat) - (q11EdgeS004G002082P02LogY ^ 2))))) + ((q11EdgeS004G002082P02LogUp - q11EdgeS004G002082P02LogDown) / q11EdgeS004G002082P02LogDown)) + ((q11EdgeS004G002082P02LogK : Rat) * L2.hi))) = q11EdgeS004G002082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082P02LogValue : QI := ⟨((1326202354241 : Rat) / 1099511627776), ((1326202354243 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P02LogValue_exact : logI q11EdgeS004G002082P02LogArgument = q11EdgeS004G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P02LogArgument q11EdgeS004G002082P02LogK q11EdgeS004G002082P02LogPositive q11EdgeS004G002082P02LogValue q11EdgeS004G002082P02LogK_exact q11EdgeS004G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02LogArgument = N3.frac (153336148627237985994710767145469518596121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (153336148627237985994710767145469518596121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153336148627237985994710767145469518596120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P02LogPositive.lo = N3.frac (1326202354241) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P02LogPositive.hi = N3.frac (1326202354243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P02LogValue.lo = N3.frac (1326202354241) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P02LogValue.hi = N3.frac (1326202354243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1326202354241 : Int) * 1099511627776 = (1326202354241 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P02LogPositive.lo = q11EdgeS004G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1326202354243 : Int) * 1099511627776 = (1326202354243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P02LogPositive.hi = q11EdgeS004G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P02AtanMagnitude : Rat := ((372019754707565024261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082P02AtanReduced : Rat := ((122218864070000000000 : Rat) / 372019754707565024261)
def q11EdgeS004G002082P02AtanRatio : Rat := ((116855701572434975739 : Rat) / 1610297882900260097044)
def q11EdgeS004G002082P02AtanDown : Rat := ((39894544983 : Rat) / 549755813888)
def q11EdgeS004G002082P02AtanUp : Rat := ((79789089967 : Rat) / 1099511627776)
def q11EdgeS004G002082P02AtanIndex : Nat := 1
theorem q11EdgeS004G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P02AtanArgument = q11EdgeS004G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P02AtanArgument = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (372019754707565024261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372019754707565024261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P02AtanMagnitude = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (372019754707565024261 : Int) * 122218864070000000000 = (372019754707565024261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P02AtanArgument = q11EdgeS004G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P02AtanMagnitude = q11EdgeS004G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P02AtanMagnitude = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (372019754707565024261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249800890637565024260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (372019754707565024261 : Int) = (122218864070000000000 : Int) * 1 * (372019754707565024261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P02AtanMagnitude) = N3.frac (122218864070000000000) (372019754707565024261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P02AtanReduced = N3.frac (122218864070000000000) (372019754707565024261) := rfl
  have hInt14 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 372019754707565024261 = (122218864070000000000 : Int) * 372019754707565024261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P02AtanMagnitude) = q11EdgeS004G002082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P02AtanIndex_exact : atIdx q11EdgeS004G002082P02AtanReduced = q11EdgeS004G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P02AtanReduced = N3.frac (122218864070000000000) (372019754707565024261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (372019754707565024261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372019754707565024260 rfl
  have hInt12 : (1 : Int) * 372019754707565024261 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605731157852434975739 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (372019754707565024261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372019754707565024260 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122218864070000000000 : Int) * 8 < (3 : Int) * 372019754707565024261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138308351562695072782 rfl
  have hBridge25 : q11EdgeS004G002082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082P02AtanIndex]
theorem q11EdgeS004G002082P02AtanRatio_exact : (q11EdgeS004G002082P02AtanReduced - (q11EdgeS004G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P02AtanReduced * ((q11EdgeS004G002082P02AtanIndex : Rat) / 4)) = q11EdgeS004G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P02AtanReduced = N3.frac (122218864070000000000) (372019754707565024261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1488079018830260097044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 4 - (1 : Int) * 372019754707565024261) * (1488079018830260097044 : Int) = (116855701572434975739 : Int) * 372019754707565024261 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082P02AtanReduced - ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (116855701572434975739) (1488079018830260097044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (372019754707565024261 : Int) = (30554716017500000000 : Int) * 372019754707565024261 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082P02AtanReduced * ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (372019754707565024261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 372019754707565024261 + (30554716017500000000 : Int) * 1) * (372019754707565024261 : Int) = (402574470725065024261 : Int) * 1 * 372019754707565024261 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P02AtanReduced * ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (402574470725065024261) (372019754707565024261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1488079018830260097044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (372019754707565024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1610297882900260097044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402574470725065024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (116855701572434975739 : Int) * 372019754707565024261 * (1610297882900260097044 : Int) = (116855701572434975739 : Int) * 1488079018830260097044 * (402574470725065024261 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P02AtanReduced - ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P02AtanReduced * ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116855701572434975739) (1610297882900260097044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P02AtanRatio = N3.frac (116855701572434975739) (1610297882900260097044) := rfl
  have hInt35 : (1610297882900260097044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1610297882900260097044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (116855701572434975739 : Int) * 1610297882900260097044 = (116855701572434975739 : Int) * 1610297882900260097044 := rfl
  have hBridge38 : ((q11EdgeS004G002082P02AtanReduced - ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P02AtanReduced * ((q11EdgeS004G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P02AtanDown_exact : rdn q11EdgeS004G002082P02AtanRatio = q11EdgeS004G002082P02AtanDown := by
  have hBridge1 : q11EdgeS004G002082P02AtanRatio = N3.frac (116855701572434975739) (1610297882900260097044) := rfl
  have hInt2 : 0 < (1610297882900260097044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79789089966 : Int) * 1610297882900260097044 ≤ (116855701572434975739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26277058859351865960 rfl
  have hInt4 : (116855701572434975739 : Int) * 1099511627776 < ((79789089966 : Int)+1) * 1610297882900260097044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1584020824040908231083 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P02AtanRatio) = N3.frac (79789089966) 1099511627776 := root129_rdn_cert (79789089966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79789089966 : Int) * 549755813888 = (39894544983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P02AtanRatio) = q11EdgeS004G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P02AtanUp_exact : rup q11EdgeS004G002082P02AtanRatio = q11EdgeS004G002082P02AtanUp := by
  have hBridge1 : q11EdgeS004G002082P02AtanRatio = N3.frac (116855701572434975739) (1610297882900260097044) := rfl
  have hInt2 : 0 < (1610297882900260097044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79789089967 : Int)-1) * 1610297882900260097044 < (116855701572434975739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26277058859351865959 rfl
  have hInt4 : (116855701572434975739 : Int) * 1099511627776 ≤ (79789089967 : Int) * 1610297882900260097044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584020824040908231084 rfl
  have hBridge5 : (rup q11EdgeS004G002082P02AtanRatio) = N3.frac (79789089967) 1099511627776 := root129_rup_cert (79789089967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P02AtanUp = N3.frac (79789089967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79789089967 : Int) * 1099511627776 = (79789089967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P02AtanRatio) = q11EdgeS004G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P02AtanH0 : Rat := ((969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G002082P02AtanH1 : Rat := ((3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G002082P02AtanH2 : Rat := ((2117774552614672138423491774444923183833750387456081432018977273669810893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G002082P02AtanH3 : Rat := ((1000684680367442341153200678394701368631716773095 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G002082P02AtanH4 : Rat := ((3310221831465624736209383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P02AtanP1 : Rat := ((1591574719400610470289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G002082P02AtanP2 : Rat := ((2533110087435131954517834796487173751743521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G002082P02AtanP3 : Rat := ((4031633976620425994660841818787657307094105477488027481518747569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G002082P02AtanP4 : Rat := ((6416646715065621855519644906605015043283759141512905056078727947101289830587365477441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G002082P02AtanP5 : Rat := ((10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G002082P02AtanP6 : Rat := ((16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G002082P02AtanH6_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 6 0 = q11EdgeS004G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P02AtanH5_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 5 1 = q11EdgeS004G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1591574719400610470289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH6)) = q11EdgeS004G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 5 0 q11EdgeS004G002082P02AtanH6 q11EdgeS004G002082P02AtanH5 q11EdgeS004G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc97f3ad4bae9d9c : q11EdgeS004G002082P02AtanH4 = N3.frac (3310221831465624736209383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanH4_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 4 2 = q11EdgeS004G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH4 = N3.frac (3310221831465624736209383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc97f3ad4bae9d9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1591574719400610470289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1591574719400610470289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH5) = N3.frac (-1591574719400610470289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1591574719400610470289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310221831465624736209383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH5)) = N3.frac (3310221831465624736209383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310221831465624736209383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310221831465624736209383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH5)) = q11EdgeS004G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 4 1 q11EdgeS004G002082P02AtanH5 q11EdgeS004G002082P02AtanH4 q11EdgeS004G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8d6a63745859050a : q11EdgeS004G002082P02AtanH3 = N3.frac (1000684680367442341153200678394701368631716773095) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanH3_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 3 3 = q11EdgeS004G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH3 = N3.frac (1000684680367442341153200678394701368631716773095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d6a63745859050a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH4 = N3.frac (3310221831465624736209383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc97f3ad4bae9d9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1591574719400610470289 : Int) * (3310221831465624736209383 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-585385042507630730261806299677601054533835743 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH4) = N3.frac (-585385042507630730261806299677601054533835743) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-585385042507630730261806299677601054533835743 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000684680367442341153200678394701368631716773095 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH4)) = N3.frac (1000684680367442341153200678394701368631716773095) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000684680367442341153200678394701368631716773095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000684680367442341153200678394701368631716773095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH4)) = q11EdgeS004G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 3 2 q11EdgeS004G002082P02AtanH4 q11EdgeS004G002082P02AtanH3 q11EdgeS004G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a83d8b389b4b8b4c : q11EdgeS004G002082P02AtanH2 = N3.frac (2117774552614672138423491774444923183833750387456081432018977273669810893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanH2_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 2 4 = q11EdgeS004G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH2 = N3.frac (2117774552614672138423491774444923183833750387456081432018977273669810893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a83d8b389b4b8b4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH3 = N3.frac (1000684680367442341153200678394701368631716773095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d6a63745859050a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1591574719400610470289 : Int) * (1000684680367442341153200678394701368631716773095 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1592664439364301621282606227280131104238235194479525394216037452074455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH3) = N3.frac (-1592664439364301621282606227280131104238235194479525394216037452074455) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1592664439364301621282606227280131104238235194479525394216037452074455 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117774552614672138423491774444923183833750387456081432018977273669810893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH3)) = N3.frac (2117774552614672138423491774444923183833750387456081432018977273669810893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117774552614672138423491774444923183833750387456081432018977273669810893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117774552614672138423491774444923183833750387456081432018977273669810893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH3)) = q11EdgeS004G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 2 3 q11EdgeS004G002082P02AtanH3 q11EdgeS004G002082P02AtanH2 q11EdgeS004G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c2f3a63cc4dcc19 : q11EdgeS004G002082P02AtanH1 = N3.frac (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanH1_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 1 5 = q11EdgeS004G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH1 = N3.frac (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c2f3a63cc4dcc19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH2 = N3.frac (2117774552614672138423491774444923183833750387456081432018977273669810893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a83d8b389b4b8b4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1591574719400610470289 : Int) * (2117774552614672138423491774444923183833750387456081432018977273669810893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3370596439331450183477538403886370344092690404235671874716138105822618439187280065746425058077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH2) = N3.frac (-3370596439331450183477538403886370344092690404235671874716138105822618439187280065746425058077) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3370596439331450183477538403886370344092690404235671874716138105822618439187280065746425058077 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH2)) = N3.frac (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH2)) = q11EdgeS004G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 1 4 q11EdgeS004G002082P02AtanH2 q11EdgeS004G002082P02AtanH1 q11EdgeS004G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1265c9cd32f31f49 : q11EdgeS004G002082P02AtanH0 = N3.frac (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanH0_exact : hsum (-q11EdgeS004G002082P02AtanDown ^ 2) 0 6 = q11EdgeS004G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge8 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (-1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P02AtanH0 = N3.frac (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1265c9cd32f31f49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P02AtanH1 = N3.frac (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c2f3a63cc4dcc19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1591574719400610470289 : Int) * (3202212463922436828051455497582393873819445526862727814179019628696417279157229611985731050882729 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1698853467909496624512837154803430241149647594489864523205050717873880907756815387575744160583404939193250417759246227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH1) = N3.frac (-1698853467909496624512837154803430241149647594489864523205050717873880907756815387575744160583404939193250417759246227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1698853467909496624512837154803430241149647594489864523205050717873880907756815387575744160583404939193250417759246227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH1)) = N3.frac (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P02AtanDown ^ 2)) * q11EdgeS004G002082P02AtanH1)) = q11EdgeS004G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P02AtanDown ^ 2) 0 5 q11EdgeS004G002082P02AtanH1 q11EdgeS004G002082P02AtanH0 q11EdgeS004G002082P02AtanH1_exact hBridge33
theorem q11EdgeS004G002082P02AtanP0_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6638bc04170006a7 : q11EdgeS004G002082P02AtanP1 = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP1_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP1 = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6638bc04170006a7
  have hBridge2 : q11EdgeS004G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP0 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1591574719400610470289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1591574719400610470289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP0 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 0 q11EdgeS004G002082P02AtanP0 q11EdgeS004G002082P02AtanP1 q11EdgeS004G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f536efd93dcc711 : q11EdgeS004G002082P02AtanP2 = N3.frac (2533110087435131954517834796487173751743521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP2_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP2 = N3.frac (2533110087435131954517834796487173751743521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f536efd93dcc711
  have hBridge2 : q11EdgeS004G002082P02AtanP1 = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6638bc04170006a7
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1591574719400610470289 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2533110087435131954517834796487173751743521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP1 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (2533110087435131954517834796487173751743521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2533110087435131954517834796487173751743521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2533110087435131954517834796487173751743521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP1 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 1 q11EdgeS004G002082P02AtanP1 q11EdgeS004G002082P02AtanP2 q11EdgeS004G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fcb9e2b23c58f163 : q11EdgeS004G002082P02AtanP3 = N3.frac (4031633976620425994660841818787657307094105477488027481518747569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP3_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP3 = N3.frac (4031633976620425994660841818787657307094105477488027481518747569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcb9e2b23c58f163
  have hBridge2 : q11EdgeS004G002082P02AtanP2 = N3.frac (2533110087435131954517834796487173751743521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f536efd93dcc711
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2533110087435131954517834796487173751743521 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4031633976620425994660841818787657307094105477488027481518747569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP2 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (4031633976620425994660841818787657307094105477488027481518747569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4031633976620425994660841818787657307094105477488027481518747569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4031633976620425994660841818787657307094105477488027481518747569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP2 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 2 q11EdgeS004G002082P02AtanP2 q11EdgeS004G002082P02AtanP3 q11EdgeS004G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0fad63e30ffa8a47 : q11EdgeS004G002082P02AtanP4 = N3.frac (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP4_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP4 = N3.frac (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fad63e30ffa8a47
  have hBridge2 : q11EdgeS004G002082P02AtanP3 = N3.frac (4031633976620425994660841818787657307094105477488027481518747569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcb9e2b23c58f163
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4031633976620425994660841818787657307094105477488027481518747569 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP3 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP3 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 3 q11EdgeS004G002082P02AtanP3 q11EdgeS004G002082P02AtanP4 q11EdgeS004G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5512389113f5f619 : q11EdgeS004G002082P02AtanP5 = N3.frac (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP5_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP5 = N3.frac (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5512389113f5f619
  have hBridge2 : q11EdgeS004G002082P02AtanP4 = N3.frac (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fad63e30ffa8a47
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6416646715065621855519644906605015043283759141512905056078727947101289830587365477441 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP4 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP4 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 4 q11EdgeS004G002082P02AtanP4 q11EdgeS004G002082P02AtanP5 q11EdgeS004G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_920bc7aba1b58d3b : q11EdgeS004G002082P02AtanP6 = N3.frac (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanP6_exact : (q11EdgeS004G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P02AtanP6 = N3.frac (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_920bc7aba1b58d3b
  have hBridge2 : q11EdgeS004G002082P02AtanP5 = N3.frac (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5512389113f5f619
  have hBridge3 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39894544983 : Int) * (39894544983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1591574719400610470289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P02AtanDown ^ 2) = (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanDown) := pow_two q11EdgeS004G002082P02AtanDown
  have hBridge10 : (q11EdgeS004G002082P02AtanDown ^ 2) = N3.frac (1591574719400610470289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10212572695023416029459743194245619818018440351772909540059468471763487347751779048058558035098162030250449 : Int) * (1591574719400610470289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P02AtanP5 * (q11EdgeS004G002082P02AtanDown ^ 2)) = N3.frac (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P02AtanP5 * (q11EdgeS004G002082P02AtanDown ^ 2)) = q11EdgeS004G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P02AtanDown ^ 2) 5 q11EdgeS004G002082P02AtanP5 q11EdgeS004G002082P02AtanP6 q11EdgeS004G002082P02AtanP5_exact hBridge19
def q11EdgeS004G002082P02AtanSeries : QI := ⟨((151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833 : Rat) / (5005 * 2 ^ 507)), ((151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G002082P02AtanShifted : QI := ⟨((63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033 : Rat) / (477313995361328125 * 2 ^ 507)), ((63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G002082P02AtanPositive : QI := ⟨((250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Rat) / (477313995361328125 * 2 ^ 507)), ((250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G002082P02AtanValue : QI := ⟨((1378102465219 : Rat) / 1099511627776), ((1378102465221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e19ae1fde3aaf3c : q11EdgeS004G002082P02AtanSeries.lo = N3.frac (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_652a3d42e9bcf70d : q11EdgeS004G002082P02AtanSeries.hi = N3.frac (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanSeries_exact : atser q11EdgeS004G002082P02AtanRatio = q11EdgeS004G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P02AtanRatio q11EdgeS004G002082P02AtanDown q11EdgeS004G002082P02AtanUp q11EdgeS004G002082P02AtanH0 q11EdgeS004G002082P02AtanP6 q11EdgeS004G002082P02AtanSeries
    q11EdgeS004G002082P02AtanDown_exact q11EdgeS004G002082P02AtanUp_exact q11EdgeS004G002082P02AtanH0_exact q11EdgeS004G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02AtanDown = N3.frac (39894544983) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P02AtanUp = N3.frac (79789089967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P02AtanH0 = N3.frac (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1265c9cd32f31f49
  have hBridge7 : q11EdgeS004G002082P02AtanP6 = N3.frac (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_920bc7aba1b58d3b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39894544983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39894544983 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (39894544983 : Int) * (969166579211250471166042710912735213916015128029778741375040898762740703541934454077671776359780916450282063263400700013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (38664459690363464581613635392607379979140593109292512161323692409154908041818771505039224457894795763350742455899791004222317184779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) = N3.frac (38664459690363464581613635392607379979140593109292512161323692409154908041818771505039224457894795763350742455899791004222317184779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39894544983 : Int) * (16254072521440229615721417361622803578483435173565895638430607662009410159458631803725428491535705037564202326016986418343409761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) = N3.frac (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat)) = N3.frac (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((38664459690363464581613635392607379979140593109292512161323692409154908041818771505039224457894795763350742455899791004222317184779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) - ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat))) = N3.frac (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((38664459690363464581613635392607379979140593109292512161323692409154908041818771505039224457894795763350742455899791004222317184779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (648448827363541472350246888929778115240380775452189036062053380896058873775819589421358533936521019371724774445797895888701217051815779063 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (151913006768670938677895986432438512238777505709318284260533032094117370733446920584580793938742468916808706987343983537633407827186453045716183858254548343 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) + ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat))) = N3.frac (151913006768670938677895986432438512238777505709318284260533032094117370733446920584580793938742468916808706987343983537633407827186453045716183858254548343) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79789089967 : Int) * 549755813888 - (39894544983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G002082P02AtanUp - q11EdgeS004G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((151913006768670938677895986432438512238777505709318284260533032094117370733446920584580793938742468916808706987343983537633407827186453045716183858254548343 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) + ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P02AtanUp - q11EdgeS004G002082P02AtanDown)) = N3.frac (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P02AtanSeries.lo = N3.frac (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e19ae1fde3aaf3c
  have hBridge52 : q11EdgeS004G002082P02AtanSeries.hi = N3.frac (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_652a3d42e9bcf70d
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) - ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat))) = q11EdgeS004G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanH0) + ((q11EdgeS004G002082P02AtanDown * q11EdgeS004G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P02AtanUp - q11EdgeS004G002082P02AtanDown)) = q11EdgeS004G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_20a52baff0691016 : q11EdgeS004G002082P02AtanShifted.lo = N3.frac (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd2fd9b5c3c05431 : q11EdgeS004G002082P02AtanShifted.hi = N3.frac (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanShifted_exact : atanS q11EdgeS004G002082P02AtanReduced = q11EdgeS004G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P02AtanReduced q11EdgeS004G002082P02AtanRatio q11EdgeS004G002082P02AtanIndex q11EdgeS004G002082P02AtanSeries q11EdgeS004G002082P02AtanShifted
    q11EdgeS004G002082P02AtanIndex_exact q11EdgeS004G002082P02AtanRatio_exact q11EdgeS004G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P02AtanSeries.lo = N3.frac (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e19ae1fde3aaf3c
  have hBridge9 : q11EdgeS004G002082P02AtanSeries.hi = N3.frac (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_652a3d42e9bcf70d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (151913006768670439372298916505504802548673029780169549167335933908559602952343630619247986557658614470737575866159067309557084562806618745779053960104669833 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082P02AtanSeries.lo) = N3.frac (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (151913006770578208147418879635327293261130386246460829878701755313117624710854755735068211776718803395059778437008892447577577767078020076755592777683012983 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082P02AtanSeries.hi) = N3.frac (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P02AtanShifted.lo = N3.frac (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20a52baff0691016
  have hBridge21 : q11EdgeS004G002082P02AtanShifted.hi = N3.frac (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2fd9b5c3c05431
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082P02AtanSeries.lo) = q11EdgeS004G002082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082P02AtanSeries.hi) = q11EdgeS004G002082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_57e7c8c5464341ab : q11EdgeS004G002082P02AtanPositive.lo = N3.frac (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ca737fd3987bfd3 : q11EdgeS004G002082P02AtanPositive.hi = N3.frac (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P02AtanPositive_exact : atanP q11EdgeS004G002082P02AtanMagnitude = q11EdgeS004G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P02AtanMagnitude q11EdgeS004G002082P02AtanReduced q11EdgeS004G002082P02AtanShifted q11EdgeS004G002082P02AtanPositive
    q11EdgeS004G002082P02AtanReduced_exact q11EdgeS004G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02AtanMagnitude = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (372019754707565024261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249800890637565024260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P02AtanShifted.lo = N3.frac (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20a52baff0691016
  have hBridge24 : q11EdgeS004G002082P02AtanShifted.hi = N3.frac (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2fd9b5c3c05431
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (63481252377226128489091719874865769847976645029097141591563148335397292619933147016851080749507237861213062440492297703482023590141249551294798079771970715491257839226311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P02AtanShifted.hi) = N3.frac (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (63481252377044189480444364504543765590043232843328771253779529358297675633469573877666659255050224698790592455031524272038353193821825732824870415583065458608459761087033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P02AtanShifted.lo) = N3.frac (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P02AtanPositive.lo = N3.frac (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57e7c8c5464341ab
  have hBridge46 : q11EdgeS004G002082P02AtanPositive.hi = N3.frac (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ca737fd3987bfd3
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P02AtanShifted.hi) = q11EdgeS004G002082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P02AtanShifted.lo) = q11EdgeS004G002082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P02AtanValue_exact : atanI q11EdgeS004G002082P02AtanArgument = q11EdgeS004G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P02AtanArgument q11EdgeS004G002082P02AtanMagnitude q11EdgeS004G002082P02AtanPositive q11EdgeS004G002082P02AtanValue
    q11EdgeS004G002082P02AtanMagnitude_exact q11EdgeS004G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02AtanArgument = N3.frac (372019754707565024261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (372019754707565024261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372019754707565024261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P02AtanPositive.lo = N3.frac (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57e7c8c5464341ab
  have hBridge10 : q11EdgeS004G002082P02AtanPositive.hi = N3.frac (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ca737fd3987bfd3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1378102465219 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97058907445189558440905361466759749365620963326634542712660968759245106270444981721460782408035528930234936398426173241200334268696908017461027337482372440225656428560384 rfl
  have hInt13 : (250664974001632608082807268675825940993622649864727817147149177058925314180532098922393249053279862717762046419070596914712274579614231343441309938601170345482658715300409 : Int) * 1099511627776 < ((1378102465219 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102932791682254167870325283462709656845857228085054169095980062702194708805304482965926507778624020710148216116935620647973644845221016692401146497781627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P02AtanPositive.lo) = N3.frac (1378102465219) 1099511627776 := root129_rdn_cert (1378102465219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1378102465221 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97111264971017268556475351399960569327153680984080446153935671759125618811745599718355189003512580450668394410791335693678651270300140662950192929888971359772639003410431 rfl
  have hInt17 : (250664974001814547092454582541785163883112215275143534515990186993083374726038877218884869623115623203621452855464668094357860738510464131357107498359665225914767662616007 : Int) * 1099511627776 ≤ (1378102465221 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102880434156426457754755293529508836884324510427608265654705359702314196264003864969032101183146969189714758104570458195495327843617784046911980905375028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G002082P02AtanPositive.hi) = N3.frac (1378102465221) 1099511627776 := root129_rup_cert (1378102465221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P02AtanValue.lo = N3.frac (1378102465219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P02AtanValue.hi = N3.frac (1378102465221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1378102465219 : Int) * 1099511627776 = (1378102465219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P02AtanPositive.lo) = q11EdgeS004G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1378102465221 : Int) * 1099511627776 = (1378102465221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P02AtanPositive.hi) = q11EdgeS004G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P02 : EV := ⟨⟨((28364208883 : Rat) / 1099511627776), ((28364208887 : Rat) / 1099511627776)⟩, ⟨((1326202354241 : Rat) / 2199023255552), ((1326202354243 : Rat) / 2199023255552)⟩, ⟨((1378102465219 : Rat) / 1099511627776), ((1378102465221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P02AtU_exact : edge q11EdgeS004G002082P02U q11EdgeS004G002082Y = q11EdgeS004G002082P02 := by
  refine q11Edge082_exact q11EdgeS004G002082P02U q11EdgeS004G002082Y q11EdgeS004G002082P02LogArgument q11EdgeS004G002082P02AtanArgument q11EdgeS004G002082P02LogValue q11EdgeS004G002082P02AtanValue q11EdgeS004G002082P02
    q11EdgeS004G002082P02LogArgument_exact q11EdgeS004G002082P02AtanArgument_exact q11EdgeS004G002082P02LogValue_exact q11EdgeS004G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P02U = N3.frac (372019754707565024261) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (372019754707565024261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372019754707565024261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P02LogValue.lo = N3.frac (1326202354241) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P02LogValue.hi = N3.frac (1326202354243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1326202354241 : Int) * (2199023255552 : Int) = (1326202354241 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) = N3.frac (1326202354241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1326202354243 : Int) * (2199023255552 : Int) = (1326202354243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) = N3.frac (1326202354243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P02AtanValue.lo = N3.frac (1378102465219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P02AtanValue.hi = N3.frac (1378102465221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1326202354241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-872820901311 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-872820901311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (372019754707565024261 : Int) * (-872820901311 : Int) * (471123468013169059715235184640000 : Int) = (-324706617609354039705625601706171 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-324706617609354039705625601706171) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1378102465219 : Int) * (368065209385288327902527488 : Int) = (263172059173645099658328125 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.lo) = N3.frac (263172059173645099658328125) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-324706617609354039705625601706171 : Int) * 368065209385288327902527488 + (263172059173645099658328125 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (12153618132911687857034398293829 : Int) * 471123468013169059715235184640000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.lo)) = N3.frac (12153618132911687857034398293829) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1326202354243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-872820901309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-872820901309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (372019754707565024261 : Int) * (-872820901309 : Int) * (471123468013169059715235184640000 : Int) = (-324706617608610000196210471657649 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-324706617608610000196210471657649) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1378102465221 : Int) * (368065209385288327902527488 : Int) = (263172059174027033608546875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.hi) = N3.frac (263172059174027033608546875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-324706617608610000196210471657649 : Int) * 368065209385288327902527488 + (263172059174027033608546875 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (12153618134144602822729528342351 : Int) * 471123468013169059715235184640000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.hi)) = N3.frac (12153618134144602822729528342351) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (28364208883 : Int) * 471123468013169059715235184640000 ≤ (12153618132911687857034398293829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276743629587873165472607768674304 rfl
  have hInt80 : (12153618132911687857034398293829 : Int) * 1099511627776 < ((28364208883 : Int)+1) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194379838425295894242627415965695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.lo))) = N3.frac (28364208883) 1099511627776 := root129_rdn_cert (28364208883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((28364208887 : Int)-1) * 471123468013169059715235184640000 < (12153618134144602822729528342351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218977566389209625333336297701375 rfl
  have hInt84 : (12153618134144602822729528342351 : Int) * 1099511627776 ≤ (28364208887 : Int) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252145901623959434381898886938624 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.hi))) = N3.frac (28364208887) 1099511627776 := root129_rup_cert (28364208887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P02.g.lo = N3.frac (28364208883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28364208883 : Int) * 1099511627776 = (28364208883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.lo))) = q11EdgeS004G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P02.g.hi = N3.frac (28364208887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28364208887 : Int) * 1099511627776 = (28364208887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P02AtanValue.hi))) = q11EdgeS004G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P02.l.lo = N3.frac (1326202354241) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1326202354241 : Int) * 2199023255552 = (1326202354241 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.lo) = q11EdgeS004G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P02.l.hi = N3.frac (1326202354243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1326202354243 : Int) * 2199023255552 = (1326202354243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P02LogValue.hi) = q11EdgeS004G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P02.a.lo = N3.frac (1378102465219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1378102465219 : Int) * 1099511627776 = (1378102465219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P02AtanValue.lo = q11EdgeS004G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P02.a.hi = N3.frac (1378102465221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1378102465221 : Int) * 1099511627776 = (1378102465221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P02AtanValue.hi = q11EdgeS004G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P02_exact : edge (q11EdgeS004G002082X - pinnedEdge 2) q11EdgeS004G002082Y = q11EdgeS004G002082P02 := by
  rw [q11EdgeS004G002082P02U_exact]
  exact q11EdgeS004G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
