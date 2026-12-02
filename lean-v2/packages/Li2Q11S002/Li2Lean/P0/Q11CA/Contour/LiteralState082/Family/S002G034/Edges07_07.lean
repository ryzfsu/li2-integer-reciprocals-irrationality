/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P07U : Rat := ((49668528498825393067 : Rat) / 39365322303305055625)
def q11EdgeS002G034082P07LogArgument : Rat := ((2528995162330897527702492426697051666489 : Rat) / 1549628600043086449806029267684344140625)
def q11EdgeS002G034082P07AtanArgument : Rat := ((49668528498825393067 : Rat) / 7876067489062500000)
theorem q11EdgeS002G034082P07U_exact : q11EdgeS002G034082X - pinnedEdge 7 = q11EdgeS002G034082P07U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (36 : Int) * 314922578426440445000) * (39365322303305055625 : Int) = (49668528498825393067 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 7) = N3.frac (49668528498825393067) (39365322303305055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P07U = N3.frac (49668528498825393067) (39365322303305055625) := rfl
  have hInt9 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49668528498825393067 : Int) * 39365322303305055625 = (49668528498825393067 : Int) * 39365322303305055625 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 7) = q11EdgeS002G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P07LogArgument_exact : q11EdgeS002G034082P07U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P07LogArgument := by
  have hBridge1 : q11EdgeS002G034082P07U = N3.frac (49668528498825393067) (39365322303305055625) := rfl
  have hInt2 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49668528498825393067 : Int) * (49668528498825393067 : Int) * (1549628600043086449806029267684344140625 : Int) = (2466962723238630254145363520447051666489 : Int) * 39365322303305055625 * 39365322303305055625 := rfl
  have hBridge6 : (q11EdgeS002G034082P07U * q11EdgeS002G034082P07U) = N3.frac (2466962723238630254145363520447051666489) (1549628600043086449806029267684344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07U ^ 2) = (q11EdgeS002G034082P07U * q11EdgeS002G034082P07U) := pow_two q11EdgeS002G034082P07U
  have hBridge8 : (q11EdgeS002G034082P07U ^ 2) = N3.frac (2466962723238630254145363520447051666489) (1549628600043086449806029267684344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2466962723238630254145363520447051666489 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 1549628600043086449806029267684344140625) * (1549628600043086449806029267684344140625 : Int) = (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P07U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P07LogArgument = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := rfl
  have hInt23 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 = (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 := rfl
  have hBridge26 : ((q11EdgeS002G034082P07U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P07AtanArgument_exact : q11EdgeS002G034082P07U / q11EdgeS002G034082Y = q11EdgeS002G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P07U = N3.frac (49668528498825393067) (39365322303305055625) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49668528498825393067 : Int) * 62984515685288089 * (7876067489062500000 : Int) = (49668528498825393067 : Int) * 39365322303305055625 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P07U / q11EdgeS002G034082Y) = N3.frac (49668528498825393067) (7876067489062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P07AtanArgument = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hInt10 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49668528498825393067 : Int) * 7876067489062500000 = (49668528498825393067 : Int) * 7876067489062500000 := rfl
  have hBridge13 : (q11EdgeS002G034082P07U / q11EdgeS002G034082Y) = q11EdgeS002G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P07LogK : Int := 1
def q11EdgeS002G034082P07LogDown : Rat := ((448600972435 : Rat) / 549755813888)
def q11EdgeS002G034082P07LogUp : Rat := ((897201944871 : Rat) / 1099511627776)
def q11EdgeS002G034082P07LogY : Rat := ((-101154841453 : Rat) / 998356786323)
theorem q11EdgeS002G034082P07LogK_exact : logRed q11EdgeS002G034082P07LogArgument = q11EdgeS002G034082P07LogK := by
  have hBridge1 : q11EdgeS002G034082P07LogArgument = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := rfl
  have hInt2 : (1549628600043086449806029267684344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-227308015053730852294206845420879195591 : Int) * 2528995162330897527702492426697051666489 + (370966869360787810907731557281982804048 : Int) * 1549628600043086449806029267684344140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P07LogArgument.num = (2528995162330897527702492426697051666489 : Int) ∧ q11EdgeS002G034082P07LogArgument.den = (1549628600043086449806029267684344140625 : Nat) := N3.canonical hInt2 (-227308015053730852294206845420879195591) (370966869360787810907731557281982804048) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2528995162330897527702492426697051666489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2528995162330897527702492426697051666489 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2528995162330897527702492426697051666489 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1549628600043086449806029267684344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1549628600043086449806029267684344140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1549628600043086449806029267684344140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2528995162330897527702492426697051666489 : Int) * 1 * (1549628600043086449806029267684344140625 : Int) = (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P07LogArgument / pow2z (0 : Int)) = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1549628600043086449806029267684344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549628600043086449806029267684344140624 rfl
  have hInt41 : (4 : Int) * 1549628600043086449806029267684344140625 < (2528995162330897527702492426697051666489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388471086820346783883360209353778436966 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2528995162330897527702492426697051666489 : Int) - (Nat.log2 1549628600043086449806029267684344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G034082P07LogDown_exact : rdn (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK) = q11EdgeS002G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogArgument = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := rfl
  have hInt10 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3099257200086172899612058535368688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2528995162330897527702492426697051666489 : Int) * 1 * (3099257200086172899612058535368688281250 : Int) = (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK) = N3.frac (2528995162330897527702492426697051666489) (3099257200086172899612058535368688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3099257200086172899612058535368688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897201944870 : Int) * 3099257200086172899612058535368688281250 ≤ (2528995162330897527702492426697051666489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2409441896195315092916828603016306110964 rfl
  have hInt18 : (2528995162330897527702492426697051666489 : Int) * 1099511627776 < ((897201944870 : Int)+1) * 3099257200086172899612058535368688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689815303890857806695229932352382170285 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK)) = N3.frac (897201944870) 1099511627776 := root129_rdn_cert (897201944870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P07LogDown = N3.frac (448600972435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897201944870 : Int) * 549755813888 = (448600972435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK)) = q11EdgeS002G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P07LogUp_exact : rup (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK) = q11EdgeS002G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogArgument = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := rfl
  have hInt10 : (1549628600043086449806029267684344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3099257200086172899612058535368688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2528995162330897527702492426697051666489 : Int) * 1 * (3099257200086172899612058535368688281250 : Int) = (2528995162330897527702492426697051666489 : Int) * 1549628600043086449806029267684344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK) = N3.frac (2528995162330897527702492426697051666489) (3099257200086172899612058535368688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3099257200086172899612058535368688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897201944871 : Int)-1) * 3099257200086172899612058535368688281250 < (2528995162330897527702492426697051666489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2409441896195315092916828603016306110963 rfl
  have hInt18 : (2528995162330897527702492426697051666489 : Int) * 1099511627776 ≤ (897201944871 : Int) * 3099257200086172899612058535368688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689815303890857806695229932352382170286 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK)) = N3.frac (897201944871) 1099511627776 := root129_rup_cert (897201944871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P07LogUp = N3.frac (897201944871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897201944871 : Int) * 1099511627776 = (897201944871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P07LogArgument / pow2z q11EdgeS002G034082P07LogK)) = q11EdgeS002G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P07LogY_exact : logCoordinate q11EdgeS002G034082P07LogDown = q11EdgeS002G034082P07LogY := by
  have hBridge1 : q11EdgeS002G034082P07LogDown = N3.frac (448600972435) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448600972435 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-101154841453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P07LogDown - (1 : Rat)) = N3.frac (-101154841453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448600972435 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (998356786323 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P07LogDown + (1 : Rat)) = N3.frac (998356786323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101154841453 : Int) * 549755813888 * (998356786323 : Int) = (-101154841453 : Int) * 549755813888 * (998356786323 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P07LogDown - (1 : Rat)) / (q11EdgeS002G034082P07LogDown + (1 : Rat))) = N3.frac (-101154841453) (998356786323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P07LogDown = ((q11EdgeS002G034082P07LogDown - (1 : Rat)) / (q11EdgeS002G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P07LogDown = N3.frac (-101154841453) (998356786323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt23 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101154841453 : Int) * 998356786323 = (-101154841453 : Int) * 998356786323 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P07LogDown = q11EdgeS002G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P07LogH0 : Rat := ((42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012 : Rat) / 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985)
def q11EdgeS002G034082P07LogH1 : Rat := ((14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603 : Rat) / 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465)
def q11EdgeS002G034082P07LogH2 : Rat := ((8534170602191551159030045499155737062063413423905024431803908459317464672 : Rat) / 42357748406332646936523528285779100912373384390919554473955330365837849585)
def q11EdgeS002G034082P07LogH3 : Rat := ((1223985008159508709625357444715747674414018760239 : Rat) / 8499459587924596277349343807267862202899621677173)
def q11EdgeS002G034082P07LogH4 : Rat := ((136493453312512409664500 : Rat) / 1218208777863230119829291)
def q11EdgeS002G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P07LogP1 : Rat := ((10232301949381567151209 : Rat) / 996716272797188279860329)
def q11EdgeS002G034082P07LogP2 : Rat := ((104700003183317819211126050303563751870161681 : Rat) / 993443328458719045404468756693646231507747988241)
def q11EdgeS002G034082P07LogP3 : Rat := ((1071322046672919207746666538675063278638146613902829607669404622329 : Rat) / 990181131576607330983666894992238722626910284463054520170384346214391289)
def q11EdgeS002G034082P07LogP4 : Rat := ((10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761 : Rat) / 986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081)
def q11EdgeS002G034082P07LogP5 : Rat := ((112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049 : Rat) / 983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649)
def q11EdgeS002G034082P07LogP6 : Rat := ((1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241 : Rat) / 980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521)
theorem q11EdgeS002G034082P07LogH6_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 6 0 = q11EdgeS002G034082P07LogH6 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P07LogH5_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 5 1 = q11EdgeS002G034082P07LogH5 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 996716272797188279860329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH6)) = q11EdgeS002G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 5 0 q11EdgeS002G034082P07LogH6 q11EdgeS002G034082P07LogH5 q11EdgeS002G034082P07LogH6_exact hBridge32
theorem q11EdgeS002G034082P07LogH4_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 4 2 = q11EdgeS002G034082P07LogH4 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH4 = N3.frac (136493453312512409664500) (1218208777863230119829291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10963879000769071078463619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (1 : Int) * (10963879000769071078463619 : Int) = (10232301949381567151209 : Int) * 996716272797188279860329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH5) = N3.frac (10232301949381567151209) (10963879000769071078463619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10963879000769071078463619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1218208777863230119829291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10963879000769071078463619 + (10232301949381567151209 : Int) * 9) * (1218208777863230119829291 : Int) = (136493453312512409664500 : Int) * 9 * 10963879000769071078463619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH5)) = N3.frac (136493453312512409664500) (1218208777863230119829291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1218208777863230119829291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1218208777863230119829291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136493453312512409664500 : Int) * 1218208777863230119829291 = (136493453312512409664500 : Int) * 1218208777863230119829291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH5)) = q11EdgeS002G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 4 1 q11EdgeS002G034082P07LogH5 q11EdgeS002G034082P07LogH4 q11EdgeS002G034082P07LogH5_exact hBridge32
theorem q11EdgeS002G034082P07LogH3_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 3 3 = q11EdgeS002G034082P07LogH3 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH3 = N3.frac (1223985008159508709625357444715747674414018760239) (8499459587924596277349343807267862202899621677173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH4 = N3.frac (136493453312512409664500) (1218208777863230119829291) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1218208777863230119829291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1214208512560656611049906258181123171842803096739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (136493453312512409664500 : Int) * (1214208512560656611049906258181123171842803096739 : Int) = (1396642228407442653635883790660643224459380500 : Int) * 996716272797188279860329 * 1218208777863230119829291 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH4) = N3.frac (1396642228407442653635883790660643224459380500) (1214208512560656611049906258181123171842803096739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1214208512560656611049906258181123171842803096739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8499459587924596277349343807267862202899621677173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1214208512560656611049906258181123171842803096739 + (1396642228407442653635883790660643224459380500 : Int) * 7) * (8499459587924596277349343807267862202899621677173 : Int) = (1223985008159508709625357444715747674414018760239 : Int) * 7 * 1214208512560656611049906258181123171842803096739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH4)) = N3.frac (1223985008159508709625357444715747674414018760239) (8499459587924596277349343807267862202899621677173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8499459587924596277349343807267862202899621677173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8499459587924596277349343807267862202899621677173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1223985008159508709625357444715747674414018760239 : Int) * 8499459587924596277349343807267862202899621677173 = (1223985008159508709625357444715747674414018760239 : Int) * 8499459587924596277349343807267862202899621677173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH4)) = q11EdgeS002G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 3 2 q11EdgeS002G034082P07LogH4 q11EdgeS002G034082P07LogH3 q11EdgeS002G034082P07LogH4_exact hBridge32
theorem q11EdgeS002G034082P07LogH2_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 2 4 = q11EdgeS002G034082P07LogH2 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH2 = N3.frac (8534170602191551159030045499155737062063413423905024431803908459317464672) (42357748406332646936523528285779100912373384390919554473955330365837849585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH3 = N3.frac (1223985008159508709625357444715747674414018760239) (8499459587924596277349343807267862202899621677173) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8499459587924596277349343807267862202899621677173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8471549681266529387304705657155820182474676878183910894791066073167569917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (1223985008159508709625357444715747674414018760239 : Int) * (8471549681266529387304705657155820182474676878183910894791066073167569917 : Int) = (12524184185004354345067968399983375917747309144222707402568477229978951 : Int) * 996716272797188279860329 * 8499459587924596277349343807267862202899621677173 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH3) = N3.frac (12524184185004354345067968399983375917747309144222707402568477229978951) (8471549681266529387304705657155820182474676878183910894791066073167569917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8471549681266529387304705657155820182474676878183910894791066073167569917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42357748406332646936523528285779100912373384390919554473955330365837849585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8471549681266529387304705657155820182474676878183910894791066073167569917 + (12524184185004354345067968399983375917747309144222707402568477229978951 : Int) * 5) * (42357748406332646936523528285779100912373384390919554473955330365837849585 : Int) = (8534170602191551159030045499155737062063413423905024431803908459317464672 : Int) * 5 * 8471549681266529387304705657155820182474676878183910894791066073167569917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH3)) = N3.frac (8534170602191551159030045499155737062063413423905024431803908459317464672) (42357748406332646936523528285779100912373384390919554473955330365837849585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42357748406332646936523528285779100912373384390919554473955330365837849585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42357748406332646936523528285779100912373384390919554473955330365837849585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8534170602191551159030045499155737062063413423905024431803908459317464672 : Int) * 42357748406332646936523528285779100912373384390919554473955330365837849585 = (8534170602191551159030045499155737062063413423905024431803908459317464672 : Int) * 42357748406332646936523528285779100912373384390919554473955330365837849585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH3)) = q11EdgeS002G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 2 3 q11EdgeS002G034082P07LogH3 q11EdgeS002G034082P07LogH2 q11EdgeS002G034082P07LogH3_exact hBridge32
theorem q11EdgeS002G034082P07LogH1_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 1 5 = q11EdgeS002G034082P07LogH1 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH1 = N3.frac (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603) (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH2 = N3.frac (8534170602191551159030045499155737062063413423905024431803908459317464672) (42357748406332646936523528285779100912373384390919554473955330365837849585) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42357748406332646936523528285779100912373384390919554473955330365837849585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (8534170602191551159030045499155737062063413423905024431803908459317464672 : Int) * (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) = (87324210489159471760486169698449802771433506144416340571905598986716642220777826995435539588448 : Int) * 996716272797188279860329 * 42357748406332646936523528285779100912373384390919554473955330365837849585 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH2) = N3.frac (87324210489159471760486169698449802771433506144416340571905598986716642220777826995435539588448) (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 + (87324210489159471760486169698449802771433506144416340571905598986716642220777826995435539588448 : Int) * 3) * (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) = (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603 : Int) * 3 * 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH2)) = N3.frac (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603) (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603 : Int) * 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 = (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603 : Int) * 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH2)) = q11EdgeS002G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 1 4 q11EdgeS002G034082P07LogH2 q11EdgeS002G034082P07LogH1 q11EdgeS002G034082P07LogH2_exact hBridge32
theorem q11EdgeS002G034082P07LogH0_exact : hsum (q11EdgeS002G034082P07LogY ^ 2) 0 6 = q11EdgeS002G034082P07LogH0 := by
  have hBridge1 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt2 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge6 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge8 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P07LogH0 = N3.frac (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012) (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P07LogH1 = N3.frac (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603) (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465) := rfl
  have hInt19 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232301949381567151209 : Int) * (14160209915702798684182108367965739682869103692550631408580433017307025679920837241008077376459603 : Int) * (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) = (144891543524097943638967373853496848102380179230473769538807947107820864341200519048467133002580009932560180354981110027 : Int) * 996716272797188279860329 * 42218657115640917637264866594801869640293010559218645204025582254960927113100178242037925510613465 := rfl
  have hBridge23 : ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH1) = N3.frac (144891543524097943638967373853496848102380179230473769538807947107820864341200519048467133002580009932560180354981110027) (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 + (144891543524097943638967373853496848102380179230473769538807947107820864341200519048467133002580009932560180354981110027 : Int) * 1) * (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) = (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012 : Int) * 1 * 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH1)) = N3.frac (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012) (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012 : Int) * 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 = (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012 : Int) * 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P07LogY ^ 2) * q11EdgeS002G034082P07LogH1)) = q11EdgeS002G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 0 5 q11EdgeS002G034082P07LogH1 q11EdgeS002G034082P07LogH0 q11EdgeS002G034082P07LogH1_exact hBridge32
theorem q11EdgeS002G034082P07LogP0_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P07LogP0 := by
  have hBridge1 : q11EdgeS002G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P07LogP1_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P07LogP1 := by
  have hBridge1 : q11EdgeS002G034082P07LogP1 = N3.frac (10232301949381567151209) (996716272797188279860329) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10232301949381567151209 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 1 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP0 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10232301949381567151209 : Int) * 996716272797188279860329 = (10232301949381567151209 : Int) * 996716272797188279860329 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP0 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 0 q11EdgeS002G034082P07LogP0 q11EdgeS002G034082P07LogP1 q11EdgeS002G034082P07LogP0_exact hBridge19
theorem q11EdgeS002G034082P07LogP2_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P07LogP2 := by
  have hBridge1 : q11EdgeS002G034082P07LogP2 = N3.frac (104700003183317819211126050303563751870161681) (993443328458719045404468756693646231507747988241) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP1 = N3.frac (10232301949381567151209) (996716272797188279860329) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993443328458719045404468756693646231507747988241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10232301949381567151209 : Int) * (10232301949381567151209 : Int) * (993443328458719045404468756693646231507747988241 : Int) = (104700003183317819211126050303563751870161681 : Int) * 996716272797188279860329 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP1 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (104700003183317819211126050303563751870161681) (993443328458719045404468756693646231507747988241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993443328458719045404468756693646231507747988241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993443328458719045404468756693646231507747988241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104700003183317819211126050303563751870161681 : Int) * 993443328458719045404468756693646231507747988241 = (104700003183317819211126050303563751870161681 : Int) * 993443328458719045404468756693646231507747988241 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP1 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 1 q11EdgeS002G034082P07LogP1 q11EdgeS002G034082P07LogP2 q11EdgeS002G034082P07LogP1_exact hBridge19
theorem q11EdgeS002G034082P07LogP3_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P07LogP3 := by
  have hBridge1 : q11EdgeS002G034082P07LogP3 = N3.frac (1071322046672919207746666538675063278638146613902829607669404622329) (990181131576607330983666894992238722626910284463054520170384346214391289) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP2 = N3.frac (104700003183317819211126050303563751870161681) (993443328458719045404468756693646231507747988241) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (993443328458719045404468756693646231507747988241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990181131576607330983666894992238722626910284463054520170384346214391289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104700003183317819211126050303563751870161681 : Int) * (10232301949381567151209 : Int) * (990181131576607330983666894992238722626910284463054520170384346214391289 : Int) = (1071322046672919207746666538675063278638146613902829607669404622329 : Int) * 993443328458719045404468756693646231507747988241 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP2 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (1071322046672919207746666538675063278638146613902829607669404622329) (990181131576607330983666894992238722626910284463054520170384346214391289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990181131576607330983666894992238722626910284463054520170384346214391289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990181131576607330983666894992238722626910284463054520170384346214391289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1071322046672919207746666538675063278638146613902829607669404622329 : Int) * 990181131576607330983666894992238722626910284463054520170384346214391289 = (1071322046672919207746666538675063278638146613902829607669404622329 : Int) * 990181131576607330983666894992238722626910284463054520170384346214391289 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP2 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 2 q11EdgeS002G034082P07LogP2 q11EdgeS002G034082P07LogP3 q11EdgeS002G034082P07LogP2_exact hBridge19
theorem q11EdgeS002G034082P07LogP4_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P07LogP4 := by
  have hBridge1 : q11EdgeS002G034082P07LogP4 = N3.frac (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761) (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP3 = N3.frac (1071322046672919207746666538675063278638146613902829607669404622329) (990181131576607330983666894992238722626910284463054520170384346214391289) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (990181131576607330983666894992238722626910284463054520170384346214391289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1071322046672919207746666538675063278638146613902829607669404622329 : Int) * (10232301949381567151209 : Int) * (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 : Int) = (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761 : Int) * 990181131576607330983666894992238722626910284463054520170384346214391289 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP3 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761) (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761 : Int) * 986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 = (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761 : Int) * 986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP3 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 3 q11EdgeS002G034082P07LogP3 q11EdgeS002G034082P07LogP4 q11EdgeS002G034082P07LogP3_exact hBridge19
theorem q11EdgeS002G034082P07LogP5_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P07LogP5 := by
  have hBridge1 : q11EdgeS002G034082P07LogP5 = N3.frac (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049) (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP4 = N3.frac (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761) (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10962090666586761476322133040645646659035766179743438879793126591269189478832213080745761 : Int) * (10232301949381567151209 : Int) * (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 : Int) = (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049 : Int) * 986929646859138334377620258060303446136719727358357939834364260505580114332211958904782674274081 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP4 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049) (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049 : Int) * 983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 = (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049 : Int) * 983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP4 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 4 q11EdgeS002G034082P07LogP4 q11EdgeS002G034082P07LogP5 q11EdgeS002G034082P07LogP4_exact hBridge19
theorem q11EdgeS002G034082P07LogP6_exact : (q11EdgeS002G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P07LogP6 := by
  have hBridge1 : q11EdgeS002G034082P07LogP6 = N3.frac (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241) (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521) := rfl
  have hBridge2 : q11EdgeS002G034082P07LogP5 = N3.frac (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049) (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649) := rfl
  have hBridge3 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hInt4 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge8 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge10 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge9.trans hBridge8
  have hInt11 : (983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112167421697013202338713357683789169938730461143432959829714918952519127396594837711190587607109214513972775049 : Int) * (10232301949381567151209 : Int) * (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 : Int) = (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241 : Int) * 983688839130485617295949544203640855737536930401742535502824371862189764665845924311016710038492327912196980072144832649 * 996716272797188279860329 := rfl
  have hBridge15 : (q11EdgeS002G034082P07LogP5 * (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241) (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241 : Int) * 980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 = (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241 : Int) * 980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 := rfl
  have hBridge19 : (q11EdgeS002G034082P07LogP5 * (q11EdgeS002G034082P07LogY ^ 2)) = q11EdgeS002G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07LogY ^ 2) 5 q11EdgeS002G034082P07LogP5 q11EdgeS002G034082P07LogP6 q11EdgeS002G034082P07LogP5_exact hBridge19
def q11EdgeS002G034082P07LogPositive : QI := ⟨((538548233989 : Rat) / 1099511627776), ((67318529249 : Rat) / 137438953472)⟩
theorem q11EdgeS002G034082P07LogPositive_exact : logPos q11EdgeS002G034082P07LogArgument q11EdgeS002G034082P07LogK = q11EdgeS002G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P07LogArgument q11EdgeS002G034082P07LogK q11EdgeS002G034082P07LogDown q11EdgeS002G034082P07LogUp q11EdgeS002G034082P07LogY q11EdgeS002G034082P07LogH0 q11EdgeS002G034082P07LogP6 q11EdgeS002G034082P07LogPositive
    q11EdgeS002G034082P07LogDown_exact q11EdgeS002G034082P07LogUp_exact q11EdgeS002G034082P07LogY_exact q11EdgeS002G034082P07LogH0_exact q11EdgeS002G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07LogDown = N3.frac (448600972435) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082P07LogUp = N3.frac (897201944871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P07LogY = N3.frac (-101154841453) (998356786323) := rfl
  have hBridge7 : q11EdgeS002G034082P07LogH0 = N3.frac (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012) (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985) := rfl
  have hBridge8 : q11EdgeS002G034082P07LogP6 = N3.frac (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241) (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448600972435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448600972434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (998356786323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998356786322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101154841453 : Int) * 1 < (0 : Int) * 998356786323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101154841452 rfl
  have hBridge16 : q11EdgeS002G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082P07LogY) = N3.frac (101154841453) (998356786323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101154841453) (998356786323))
  have hInt18 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101154841453 : Int) * (42224914106328204905743475653675911232430348868638348899381850521212605241713498392353070840204751815065430994552287840012 : Int) * (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) = (-4271254491792172751222578088836752337361793771672590106912668139179006496530605671928445268438589167910157649075048783174833689617436 : Int) * 998356786323 * 42080022562804106962104508279822414384327968689407875129843042574104784377372297873304603707202171805132870814197306729985 := rfl
  have hBridge22 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0) = N3.frac (-4271254491792172751222578088836752337361793771672590106912668139179006496530605671928445268438589167910157649075048783174833689617436) (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4271254491792172751222578088836752337361793771672590106912668139179006496530605671928445268438589167910157649075048783174833689617436 : Int) * (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) = (-8542508983584345502445156177673504674723587543345180213825336278358012993061211343856890536877178335820315298150097566349667379234872 : Int) * 1 * 42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) = N3.frac (-8542508983584345502445156177673504674723587543345180213825336278358012993061211343856890536877178335820315298150097566349667379234872) (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978847570228580885290599151247359486987777511810843993090926920415099276981773918098431672026942777783969790016034461425520014461862724869527589991654837283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101154841453 : Int) * (1147730927687452481324535951940615201455002392357706006549041256532937761091275699650355385635333536340082117004651537801431125384241 : Int) * (978847570228580885290599151247359486987777511810843993090926920415099276981773918098431672026942777783969790016034461425520014461862724869527589991654837283 : Int) = (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 998356786323 * 980458673330330559605073271365454334014749474467016757311930073667417194464983748090877324285137279609646935080900528275058115174687612799081521 := rfl
  have hBridge32 : ((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) = N3.frac (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173) (978847570228580885290599151247359486987777511810843993090926920415099276981773918098431672026942777783969790016034461425520014461862724869527589991654837283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (998356786323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101154841453 : Int) * (-101154841453 : Int) * (996716272797188279860329 : Int) = (10232301949381567151209 : Int) * 998356786323 * 998356786323 := rfl
  have hBridge37 : (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) = N3.frac (10232301949381567151209) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082P07LogY ^ 2) = (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogY) := pow_two q11EdgeS002G034082P07LogY
  have hBridge39 : (q11EdgeS002G034082P07LogY ^ 2) = N3.frac (10232301949381567151209) (996716272797188279860329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 996716272797188279860329 - (10232301949381567151209 : Int) * 1) * (996716272797188279860329 : Int) = (986483970847806712709120 : Int) * 1 * 996716272797188279860329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2)) = N3.frac (986483970847806712709120) (996716272797188279860329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (978847570228580885290599151247359486987777511810843993090926920415099276981773918098431672026942777783969790016034461425520014461862724869527589991654837283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (996716272797188279860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (968798708607320543374062139556148453262999403523414330014565610053059526827183376953226523598007301375633776845150100092074362470463836313803904296146698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (986483970847806712709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 996716272797188279860329 * (968798708607320543374062139556148453262999403523414330014565610053059526827183376953226523598007301375633776845150100092074362470463836313803904296146698240 : Int) = (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 978847570228580885290599151247359486987777511810843993090926920415099276981773918098431672026942777783969790016034461425520014461862724869527589991654837283 * (986483970847806712709120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))) = N3.frac (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173) (968798708607320543374062139556148453262999403523414330014565610053059526827183376953226523598007301375633776845150100092074362470463836313803904296146698240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (968798708607320543374062139556148453262999403523414330014565610053059526827183376953226523598007301375633776845150100092074362470463836313803904296146698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) = (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 1 * 968798708607320543374062139556148453262999403523414330014565610053059526827183376953226523598007301375633776845150100092074362470463836313803904296146698240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2)))) = N3.frac (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173) (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((897201944871 : Int) * 549755813888 - (448600972435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897201944870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448600972435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (897201944870 : Int) = (1 : Int) * 1099511627776 * (448600972435 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) / q11EdgeS002G034082P07LogDown) = N3.frac (1) (897201944870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8542508983584345502445156177673504674723587543345180213825336278358012993061211343856890536877178335820315298150097566349667379234872 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 - (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155) * (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) = (-98497965776952615380125617838551543729784478943008401654987258174559909917390721740942870497833765630969231707537747629893239264292937961438521927274116061 : Int) * 42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) = N3.frac (-98497965776952615380125617838551543729784478943008401654987258174559909917390721740942870497833765630969231707537747629893239264292937961438521927274116061) (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98497965776952615380125617838551543729784478943008401654987258174559909917390721740942870497833765630969231707537747629893239264292937961438521927274116061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120) * (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Int) = (22627075283402205652688204970927117275571511159661105527621062860891138658314840513843871308906939306190951357426358137883496716498330335279207841375231958805822455731379 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogK : Rat) * L2.lo)) = N3.frac (22627075283402205652688204970927117275571511159661105527621062860891138658314840513843871308906939306190951357426358137883496716498330335279207841375231958805822455731379) (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8542508983584345502445156177673504674723587543345180213825336278358012993061211343856890536877178335820315298150097566349667379234872 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 + (116098540020928863685854877657351358374462421912679449955254047973745219695504785659643346569046837543254820434606121569816401684742262059742173 : Int) * 42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155) * (96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824 : Int) = (-19699593155344083660016752022235966794893955245251895362232379854929880364288646260310372185302895787566227606490247597804805404230661031613807480630926343 : Int) * 42010876094200438662072607231113650449880479436803812344398176335683722109652263784118271569203432293018572702073143589789724501995155 * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) = N3.frac (-19699593155344083660016752022235966794893955245251895362232379854929880364288646260310372185302895787566227606490247597804805404230661031613807480630926343) (96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897201944870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19699593155344083660016752022235966794893955245251895362232379854929880364288646260310372185302895787566227606490247597804805404230661031613807480630926343 : Int) * 897201944870 + (1 : Int) * 96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824) * (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) = (-98497965776180518273034836052947446618969466223201536491873760185166330218584268404647689742317864745532921942776371111556092258576671755462900319383931939 : Int) * 96879870860732054337406213955614845326299940352341433001456561005305952682718337695322652359800730137563377684515010009207436247046383631380390429614669824 * 897201944870 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) / q11EdgeS002G034082P07LogDown)) = N3.frac (-98497965776180518273034836052947446618969466223201536491873760185166330218584268404647689742317864745532921942776371111556092258576671755462900319383931939) (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98497965776180518273034836052947446618969466223201536491873760185166330218584268404647689742317864745532921942776371111556092258576671755462900319383931939 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120) * (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Int) = (22627075283475838570814805345140122091865422501288697556214602832352938934481159039284250501157142684287810624333132674876996843731725077865501900091568785145248682552141 : Int) * 484399354303660271687031069778074226631499701761707165007282805026529763413591688476613261799003650687816888422575050046037181235231918156901952148073349120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) / q11EdgeS002G034082P07LogDown)) + ((q11EdgeS002G034082P07LogK : Rat) * L2.hi)) = N3.frac (22627075283475838570814805345140122091865422501288697556214602832352938934481159039284250501157142684287810624333132674876996843731725077865501900091568785145248682552141) (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538548233989 : Int) * 46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 ≤ (22627075283402205652688204970927117275571511159661105527621062860891138658314840513843871308906939306190951357426358137883496716498330335279207841375231958805822455731379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26373647598749519205075541149584269134938766626536476953982539464002025485225453793376145462954608720464694192790298104610190703789351790457279937798825407662224891183104 rfl
  have hInt115 : (22627075283402205652688204970927117275571511159661105527621062860891138658314840513843871308906939306190951357426358137883496716498330335279207841375231958805822455731379 : Int) * 1099511627776 < ((538548233989 : Int)+1) * 46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19822274709567691153261009541836689062797945043548205988148770524642551866687205706422940325677178645240499176367020968688948436838692162189161726713174592337775108816895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogK : Rat) * L2.lo))) = N3.frac (538548233989) 1099511627776 := root129_rdn_cert (538548233989 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538548233992 : Int)-1) * 46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 < (22627075283475838570814805345140122091865422501288697556214602832352938934481159039284250501157142684287810624333132674876996843731725077865501900091568785145248682552141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14942052649390412384394100278188659610247083840492180969804527337748089593655527703479134404022751538912027066027713984064873309949952531761621581131187545224040903868415 rfl
  have hInt119 : (22627075283475838570814805345140122091865422501288697556214602832352938934481159039284250501157142684287810624333132674876996843731725077865501900091568785145248682552141 : Int) * 1099511627776 ≤ (538548233992 : Int) * 46195922308317210358336550691420958197736711670084682942131309988644577351912659499799085788631787365705193369157319073299139140628043952646441664512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31253869658926797973942450413232298587489627829592501972326782650896487758257131796319951384609035826793166303129605089234265830678091420884820083380812454775959096131584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) / q11EdgeS002G034082P07LogDown)) + ((q11EdgeS002G034082P07LogK : Rat) * L2.hi))) = N3.frac (538548233992) 1099511627776 := root129_rup_cert (538548233992 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082P07LogPositive.lo = N3.frac (538548233989) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G034082P07LogPositive.hi = N3.frac (67318529249) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538548233989 : Int) * 1099511627776 = (538548233989 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogK : Rat) * L2.lo))) = q11EdgeS002G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538548233992 : Int) * 137438953472 = (67318529249 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082P07LogY * q11EdgeS002G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P07LogY) * q11EdgeS002G034082P07LogP6) / ((1 : Rat) - (q11EdgeS002G034082P07LogY ^ 2))))) + ((q11EdgeS002G034082P07LogUp - q11EdgeS002G034082P07LogDown) / q11EdgeS002G034082P07LogDown)) + ((q11EdgeS002G034082P07LogK : Rat) * L2.hi))) = q11EdgeS002G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082P07LogValue : QI := ⟨((538548233989 : Rat) / 1099511627776), ((67318529249 : Rat) / 137438953472)⟩
theorem q11EdgeS002G034082P07LogValue_exact : logI q11EdgeS002G034082P07LogArgument = q11EdgeS002G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P07LogArgument q11EdgeS002G034082P07LogK q11EdgeS002G034082P07LogPositive q11EdgeS002G034082P07LogValue q11EdgeS002G034082P07LogK_exact q11EdgeS002G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07LogArgument = N3.frac (2528995162330897527702492426697051666489) (1549628600043086449806029267684344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1549628600043086449806029267684344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549628600043086449806029267684344140624 rfl
  have hInt7 : (0 : Int) * 1549628600043086449806029267684344140625 < (2528995162330897527702492426697051666489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2528995162330897527702492426697051666488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P07LogPositive.lo = N3.frac (538548233989) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P07LogPositive.hi = N3.frac (67318529249) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G034082P07LogValue.lo = N3.frac (538548233989) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P07LogValue.hi = N3.frac (67318529249) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (538548233989 : Int) * 1099511627776 = (538548233989 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P07LogPositive.lo = q11EdgeS002G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67318529249 : Int) * 137438953472 = (67318529249 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G034082P07LogPositive.hi = q11EdgeS002G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P07AtanMagnitude : Rat := ((49668528498825393067 : Rat) / 7876067489062500000)
def q11EdgeS002G034082P07AtanReduced : Rat := ((7876067489062500000 : Rat) / 49668528498825393067)
def q11EdgeS002G034082P07AtanRatio : Rat := ((-18164258542575393067 : Rat) / 206550181484364072268)
def q11EdgeS002G034082P07AtanDown : Rat := ((-48346153303 : Rat) / 549755813888)
def q11EdgeS002G034082P07AtanUp : Rat := ((-96692306605 : Rat) / 1099511627776)
def q11EdgeS002G034082P07AtanIndex : Nat := 1
theorem q11EdgeS002G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P07AtanArgument = q11EdgeS002G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P07AtanArgument = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7876067489062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876067489062499999 rfl
  have hInt5 : (0 : Int) * 7876067489062500000 ≤ (49668528498825393067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49668528498825393067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P07AtanMagnitude = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hInt8 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49668528498825393067 : Int) * 7876067489062500000 = (49668528498825393067 : Int) * 7876067489062500000 := rfl
  have hBridge11 : q11EdgeS002G034082P07AtanArgument = q11EdgeS002G034082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P07AtanMagnitude = q11EdgeS002G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P07AtanMagnitude = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7876067489062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876067489062499999 rfl
  have hInt5 : (1 : Int) * 7876067489062500000 < (49668528498825393067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41792461009762893066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7876067489062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7876067489062500000 * (49668528498825393067 : Int) = (7876067489062500000 : Int) * 1 * (49668528498825393067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P07AtanMagnitude) = N3.frac (7876067489062500000) (49668528498825393067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P07AtanReduced = N3.frac (7876067489062500000) (49668528498825393067) := rfl
  have hInt14 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7876067489062500000 : Int) * 49668528498825393067 = (7876067489062500000 : Int) * 49668528498825393067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P07AtanMagnitude) = q11EdgeS002G034082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P07AtanIndex_exact : atIdx q11EdgeS002G034082P07AtanReduced = q11EdgeS002G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P07AtanReduced = N3.frac (7876067489062500000) (49668528498825393067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49668528498825393067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49668528498825393066 rfl
  have hInt12 : (1 : Int) * 49668528498825393067 ≤ (7876067489062500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13340011413674606933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49668528498825393067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49668528498825393066 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7876067489062500000 : Int) * 8 < (3 : Int) * 49668528498825393067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85997045583976179200 rfl
  have hBridge25 : q11EdgeS002G034082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G034082P07AtanIndex]
theorem q11EdgeS002G034082P07AtanRatio_exact : (q11EdgeS002G034082P07AtanReduced - (q11EdgeS002G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P07AtanReduced * ((q11EdgeS002G034082P07AtanIndex : Rat) / 4)) = q11EdgeS002G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P07AtanReduced = N3.frac (7876067489062500000) (49668528498825393067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G034082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G034082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198674113995301572268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7876067489062500000 : Int) * 4 - (1 : Int) * 49668528498825393067) * (198674113995301572268 : Int) = (-18164258542575393067 : Int) * 49668528498825393067 * 4 := rfl
  have hBridge16 : (q11EdgeS002G034082P07AtanReduced - ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-18164258542575393067) (198674113995301572268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7876067489062500000 : Int) * (1 : Int) * (49668528498825393067 : Int) = (1969016872265625000 : Int) * 49668528498825393067 * 4 := rfl
  have hBridge22 : (q11EdgeS002G034082P07AtanReduced * ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1969016872265625000) (49668528498825393067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 49668528498825393067 + (1969016872265625000 : Int) * 1) * (49668528498825393067 : Int) = (51637545371091018067 : Int) * 1 * 49668528498825393067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P07AtanReduced * ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51637545371091018067) (49668528498825393067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (198674113995301572268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49668528498825393067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206550181484364072268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51637545371091018067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-18164258542575393067 : Int) * 49668528498825393067 * (206550181484364072268 : Int) = (-18164258542575393067 : Int) * 198674113995301572268 * (51637545371091018067 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P07AtanReduced - ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P07AtanReduced * ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-18164258542575393067) (206550181484364072268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P07AtanRatio = N3.frac (-18164258542575393067) (206550181484364072268) := rfl
  have hInt35 : (206550181484364072268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (206550181484364072268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-18164258542575393067 : Int) * 206550181484364072268 = (-18164258542575393067 : Int) * 206550181484364072268 := rfl
  have hBridge38 : ((q11EdgeS002G034082P07AtanReduced - ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P07AtanReduced * ((q11EdgeS002G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P07AtanDown_exact : rdn q11EdgeS002G034082P07AtanRatio = q11EdgeS002G034082P07AtanDown := by
  have hBridge1 : q11EdgeS002G034082P07AtanRatio = N3.frac (-18164258542575393067) (206550181484364072268) := rfl
  have hInt2 : 0 < (206550181484364072268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96692306606 : Int) * 206550181484364072268 ≤ (-18164258542575393067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119891240368002773416 rfl
  have hInt4 : (-18164258542575393067 : Int) * 1099511627776 < ((-96692306606 : Int)+1) * 206550181484364072268 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86658941116361298851 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P07AtanRatio) = N3.frac (-96692306606) 1099511627776 := root129_rdn_cert (-96692306606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96692306606 : Int) * 549755813888 = (-48346153303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P07AtanRatio) = q11EdgeS002G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P07AtanUp_exact : rup q11EdgeS002G034082P07AtanRatio = q11EdgeS002G034082P07AtanUp := by
  have hBridge1 : q11EdgeS002G034082P07AtanRatio = N3.frac (-18164258542575393067) (206550181484364072268) := rfl
  have hInt2 : 0 < (206550181484364072268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96692306605 : Int)-1) * 206550181484364072268 < (-18164258542575393067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119891240368002773415 rfl
  have hInt4 : (-18164258542575393067 : Int) * 1099511627776 ≤ (-96692306605 : Int) * 206550181484364072268 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86658941116361298852 rfl
  have hBridge5 : (rup q11EdgeS002G034082P07AtanRatio) = N3.frac (-96692306605) 1099511627776 := root129_rup_cert (-96692306605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P07AtanUp = N3.frac (-96692306605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96692306605 : Int) * 1099511627776 = (-96692306605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P07AtanRatio) = q11EdgeS002G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P07AtanH0 : Rat := ((1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G034082P07AtanH1 : Rat := ((1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G034082P07AtanH2 : Rat := ((2718084108094531650633508845750623087672578200993458052961301978348421091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G034082P07AtanH3 : Rat := ((8988991157295907543001272833583578553452085100575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G034082P07AtanH4 : Rat := ((3303509849087455630153703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P07AtanP1 : Rat := ((2337350539197177809809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G034082P07AtanP2 : Rat := ((5463207543085337841110690362783074176616481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G034082P07AtanP3 : Rat := ((12769431096576603423794743396004158332461043273554482765752862129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G034082P07AtanP4 : Rat := ((29846636658824533523525800722913228063010427394196020919893307600195823678569360823361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G034082P07AtanP5 : Rat := ((69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G034082P07AtanP6 : Rat := ((163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G034082P07AtanH6_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 6 0 = q11EdgeS002G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P07AtanH5_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 5 1 = q11EdgeS002G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2337350539197177809809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH6)) = q11EdgeS002G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 5 0 q11EdgeS002G034082P07AtanH6 q11EdgeS002G034082P07AtanH5 q11EdgeS002G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec31a664a3e24ada : q11EdgeS002G034082P07AtanH4 = N3.frac (3303509849087455630153703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanH4_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 4 2 = q11EdgeS002G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH4 = N3.frac (3303509849087455630153703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec31a664a3e24ada
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2337350539197177809809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2337350539197177809809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH5) = N3.frac (-2337350539197177809809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2337350539197177809809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303509849087455630153703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH5)) = N3.frac (3303509849087455630153703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303509849087455630153703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303509849087455630153703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH5)) = q11EdgeS002G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 4 1 q11EdgeS002G034082P07AtanH5 q11EdgeS002G034082P07AtanH4 q11EdgeS002G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b8f55f5c9644274 : q11EdgeS002G034082P07AtanH3 = N3.frac (8988991157295907543001272833583578553452085100575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanH3_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 3 3 = q11EdgeS002G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH3 = N3.frac (8988991157295907543001272833583578553452085100575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b8f55f5c9644274
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH4 = N3.frac (3303509849087455630153703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec31a664a3e24ada
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2337350539197177809809 : Int) * (3303509849087455630153703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7721460527007751912003866978346090095571072727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH4) = N3.frac (-7721460527007751912003866978346090095571072727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7721460527007751912003866978346090095571072727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988991157295907543001272833583578553452085100575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH4)) = N3.frac (8988991157295907543001272833583578553452085100575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988991157295907543001272833583578553452085100575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988991157295907543001272833583578553452085100575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH4)) = q11EdgeS002G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 3 2 q11EdgeS002G034082P07AtanH4 q11EdgeS002G034082P07AtanH3 q11EdgeS002G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fae933bd82cf2d30 : q11EdgeS002G034082P07AtanH2 = N3.frac (2718084108094531650633508845750623087672578200993458052961301978348421091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanH2_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 2 4 = q11EdgeS002G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH2 = N3.frac (2718084108094531650633508845750623087672578200993458052961301978348421091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fae933bd82cf2d30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH3 = N3.frac (8988991157295907543001272833583578553452085100575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b8f55f5c9644274
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2337350539197177809809 : Int) * (8988991157295907543001272833583578553452085100575 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3001489046906321838130895142215798299612190397203004576611522855220025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH3) = N3.frac (-3001489046906321838130895142215798299612190397203004576611522855220025) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3001489046906321838130895142215798299612190397203004576611522855220025 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2718084108094531650633508845750623087672578200993458052961301978348421091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH3)) = N3.frac (2718084108094531650633508845750623087672578200993458052961301978348421091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2718084108094531650633508845750623087672578200993458052961301978348421091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2718084108094531650633508845750623087672578200993458052961301978348421091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH3)) = q11EdgeS002G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 2 3 q11EdgeS002G034082P07AtanH3 q11EdgeS002G034082P07AtanH2 q11EdgeS002G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8209a92bbacb7934 : q11EdgeS002G034082P07AtanH1 = N3.frac (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanH1_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 1 5 = q11EdgeS002G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH1 = N3.frac (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8209a92bbacb7934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH2 = N3.frac (2718084108094531650633508845750623087672578200993458052961301978348421091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fae933bd82cf2d30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2337350539197177809809 : Int) * (2718084108094531650633508845750623087672578200993458052961301978348421091 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-6353115355638033687871520551278031575107080390636057472543157172054471417571618458816642281619 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH2) = N3.frac (-6353115355638033687871520551278031575107080390636057472543157172054471417571618458816642281619) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-6353115355638033687871520551278031575107080390636057472543157172054471417571618458816642281619 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH2)) = N3.frac (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH2)) = q11EdgeS002G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 1 4 q11EdgeS002G034082P07AtanH2 q11EdgeS002G034082P07AtanH1 q11EdgeS002G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af28aaa4c5ee1e54 : q11EdgeS002G034082P07AtanH0 = N3.frac (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanH0_exact : hsum (-q11EdgeS002G034082P07AtanDown ^ 2) 0 6 = q11EdgeS002G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge8 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (-2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P07AtanH0 = N3.frac (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af28aaa4c5ee1e54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P07AtanH1 = N3.frac (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8209a92bbacb7934
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2337350539197177809809 : Int) * (1370357278890261042855794813503316104789917318784550298157386004119610586214481861048170640314221 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3203005324706929017277096769105962283768579214727576495254912165297699324827420214182406852781656139618374216335993789 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH1) = N3.frac (-3203005324706929017277096769105962283768579214727576495254912165297699324827420214182406852781656139618374216335993789) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3203005324706929017277096769105962283768579214727576495254912165297699324827420214182406852781656139618374216335993789 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH1)) = N3.frac (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P07AtanDown ^ 2)) * q11EdgeS002G034082P07AtanH1)) = q11EdgeS002G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P07AtanDown ^ 2) 0 5 q11EdgeS002G034082P07AtanH1 q11EdgeS002G034082P07AtanH0 q11EdgeS002G034082P07AtanH1_exact hBridge33
theorem q11EdgeS002G034082P07AtanP0_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5525921a919208a7 : q11EdgeS002G034082P07AtanP1 = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP1_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP1 = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5525921a919208a7
  have hBridge2 : q11EdgeS002G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP0 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2337350539197177809809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2337350539197177809809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP0 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 0 q11EdgeS002G034082P07AtanP0 q11EdgeS002G034082P07AtanP1 q11EdgeS002G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a23ff8d8315cad8 : q11EdgeS002G034082P07AtanP2 = N3.frac (5463207543085337841110690362783074176616481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP2_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP2 = N3.frac (5463207543085337841110690362783074176616481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3a23ff8d8315cad8
  have hBridge2 : q11EdgeS002G034082P07AtanP1 = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5525921a919208a7
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2337350539197177809809 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5463207543085337841110690362783074176616481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP1 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (5463207543085337841110690362783074176616481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5463207543085337841110690362783074176616481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5463207543085337841110690362783074176616481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP1 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 1 q11EdgeS002G034082P07AtanP1 q11EdgeS002G034082P07AtanP2 q11EdgeS002G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddd4c82fc656dc96 : q11EdgeS002G034082P07AtanP3 = N3.frac (12769431096576603423794743396004158332461043273554482765752862129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP3_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP3 = N3.frac (12769431096576603423794743396004158332461043273554482765752862129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ddd4c82fc656dc96
  have hBridge2 : q11EdgeS002G034082P07AtanP2 = N3.frac (5463207543085337841110690362783074176616481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3a23ff8d8315cad8
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5463207543085337841110690362783074176616481 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12769431096576603423794743396004158332461043273554482765752862129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP2 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (12769431096576603423794743396004158332461043273554482765752862129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12769431096576603423794743396004158332461043273554482765752862129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12769431096576603423794743396004158332461043273554482765752862129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP2 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 2 q11EdgeS002G034082P07AtanP2 q11EdgeS002G034082P07AtanP3 q11EdgeS002G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4198a2d76edeefbf : q11EdgeS002G034082P07AtanP4 = N3.frac (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP4_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP4 = N3.frac (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4198a2d76edeefbf
  have hBridge2 : q11EdgeS002G034082P07AtanP3 = N3.frac (12769431096576603423794743396004158332461043273554482765752862129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ddd4c82fc656dc96
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12769431096576603423794743396004158332461043273554482765752862129 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP3 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP3 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 3 q11EdgeS002G034082P07AtanP3 q11EdgeS002G034082P07AtanP4 q11EdgeS002G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_baa446a867d290b4 : q11EdgeS002G034082P07AtanP5 = N3.frac (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP5_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP5 = N3.frac (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baa446a867d290b4
  have hBridge2 : q11EdgeS002G034082P07AtanP4 = N3.frac (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4198a2d76edeefbf
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29846636658824533523525800722913228063010427394196020919893307600195823678569360823361 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP4 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP4 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 4 q11EdgeS002G034082P07AtanP4 q11EdgeS002G034082P07AtanP5 q11EdgeS002G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a6bb2021aff2af9 : q11EdgeS002G034082P07AtanP6 = N3.frac (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanP6_exact : (q11EdgeS002G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P07AtanP6 = N3.frac (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a6bb2021aff2af9
  have hBridge2 : q11EdgeS002G034082P07AtanP5 = N3.frac (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baa446a867d290b4
  have hBridge3 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48346153303 : Int) * (-48346153303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2337350539197177809809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P07AtanDown ^ 2) = (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanDown) := pow_two q11EdgeS002G034082P07AtanDown
  have hBridge10 : (q11EdgeS002G034082P07AtanDown ^ 2) = N3.frac (2337350539197177809809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69762052287725776984188630592712738225354367623862946489484484825217812811216404601817365319222370902148049 : Int) * (2337350539197177809809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P07AtanP5 * (q11EdgeS002G034082P07AtanDown ^ 2)) = N3.frac (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P07AtanP5 * (q11EdgeS002G034082P07AtanDown ^ 2)) = q11EdgeS002G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P07AtanDown ^ 2) 5 q11EdgeS002G034082P07AtanP5 q11EdgeS002G034082P07AtanP6 q11EdgeS002G034082P07AtanP5_exact hBridge19
def q11EdgeS002G034082P07AtanSeries : QI := ⟨((-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641 : Rat) / (6435 * 2 ^ 507)), ((-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G034082P07AtanShifted : QI := ⟨((40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471 : Rat) / (613689422607421875 * 2 ^ 507)), ((40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G034082P07AtanPositive : QI := ⟨((363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Rat) / (613689422607421875 * 2 ^ 507)), ((363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G034082P07AtanValue : QI := ⟨((1554196133087 : Rat) / 1099511627776), ((1554196133089 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d12ba9b7a2a0c4c4 : q11EdgeS002G034082P07AtanSeries.lo = N3.frac (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2d3d92b709209db : q11EdgeS002G034082P07AtanSeries.hi = N3.frac (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanSeries_exact : atser q11EdgeS002G034082P07AtanRatio = q11EdgeS002G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P07AtanRatio q11EdgeS002G034082P07AtanDown q11EdgeS002G034082P07AtanUp q11EdgeS002G034082P07AtanH0 q11EdgeS002G034082P07AtanP6 q11EdgeS002G034082P07AtanSeries
    q11EdgeS002G034082P07AtanDown_exact q11EdgeS002G034082P07AtanUp_exact q11EdgeS002G034082P07AtanH0_exact q11EdgeS002G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07AtanDown = N3.frac (-48346153303) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082P07AtanUp = N3.frac (-96692306605) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P07AtanH0 = N3.frac (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af28aaa4c5ee1e54
  have hBridge7 : q11EdgeS002G034082P07AtanP6 = N3.frac (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a6bb2021aff2af9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48346153303 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48346153302 rfl
  have hBridge11 : q11EdgeS002G034082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-48346153303 : Int) * (1245052550977070172427722893603443723061157560873617773945347022881206766396204211955421548101972471361135600516583937091 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-60193501499828656993979334701354848323847799882633479507387346311749471085831797668491115566527549777111238818745733016468793861573 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) = N3.frac (-60193501499828656993979334701354848323847799882633479507387346311749471085831797668491115566527549777111238818745733016468793861573) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G034082P07AtanDown) = N3.frac (48346153303) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48346153303) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48346153303 : Int) * (163058370530217556596061796792884103566388005870810734920290233751146091534020913043188891056962252523660759809470214755282412641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) = N3.frac (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat)) = N3.frac (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-60193501499828656993979334701354848323847799882633479507387346311749471085831797668491115566527549777111238818745733016468793861573 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) - (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat))) = N3.frac (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-60193501499828656993979334701354848323847799882633479507387346311749471085831797668491115566527549777111238818745733016468793861573 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7883244978991275385135282473810408610532323569810679803354447126186613693253045501994042387026462765993101728514108073771216150601491103223 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-236500803942499099207036799246509572109959777384034243662214860580486977833571314204016250020703977171527899371553613784858614412408318382484640752153472871 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) + (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat))) = N3.frac (-236500803942499099207036799246509572109959777384034243662214860580486977833571314204016250020703977171527899371553613784858614412408318382484640752153472871) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-96692306605 : Int) * 549755813888 - (-48346153303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G034082P07AtanUp - q11EdgeS002G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-236500803942499099207036799246509572109959777384034243662214860580486977833571314204016250020703977171527899371553613784858614412408318382484640752153472871 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) + (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P07AtanUp - q11EdgeS002G034082P07AtanDown)) = N3.frac (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G034082P07AtanSeries.lo = N3.frac (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d12ba9b7a2a0c4c4
  have hBridge53 : q11EdgeS002G034082P07AtanSeries.hi = N3.frac (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2d3d92b709209db
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) - (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat))) = q11EdgeS002G034082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G034082P07AtanDown * q11EdgeS002G034082P07AtanH0) + (((-q11EdgeS002G034082P07AtanDown) * q11EdgeS002G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P07AtanUp - q11EdgeS002G034082P07AtanDown)) = q11EdgeS002G034082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ca34383a1d42a8a2 : q11EdgeS002G034082P07AtanShifted.lo = N3.frac (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd25dc94543a6300 : q11EdgeS002G034082P07AtanShifted.hi = N3.frac (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanShifted_exact : atanS q11EdgeS002G034082P07AtanReduced = q11EdgeS002G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P07AtanReduced q11EdgeS002G034082P07AtanRatio q11EdgeS002G034082P07AtanIndex q11EdgeS002G034082P07AtanSeries q11EdgeS002G034082P07AtanShifted
    q11EdgeS002G034082P07AtanIndex_exact q11EdgeS002G034082P07AtanRatio_exact q11EdgeS002G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G034082P07AtanSeries.lo = N3.frac (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d12ba9b7a2a0c4c4
  have hBridge9 : q11EdgeS002G034082P07AtanSeries.hi = N3.frac (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2d3d92b709209db
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-236500803942506903619566000609140856039608849688558670662548973153492298736226238951572570535750951273491055569691946955569843379401351886473736228345663641 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G034082P07AtanSeries.lo) = N3.frac (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-236500803940046895603364507985652567938363216693422399295997930727486651291189811867675284229020118556633664650555873757787538775404875056862543570031161191 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G034082P07AtanSeries.hi) = N3.frac (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G034082P07AtanShifted.lo = N3.frac (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca34383a1d42a8a2
  have hBridge21 : q11EdgeS002G034082P07AtanShifted.hi = N3.frac (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd25dc94543a6300
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G034082P07AtanSeries.lo) = q11EdgeS002G034082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G034082P07AtanSeries.hi) = q11EdgeS002G034082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G034082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_872fb2aba8935607 : q11EdgeS002G034082P07AtanPositive.lo = N3.frac (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bff909e8b615fdf9 : q11EdgeS002G034082P07AtanPositive.hi = N3.frac (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P07AtanPositive_exact : atanP q11EdgeS002G034082P07AtanMagnitude = q11EdgeS002G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P07AtanMagnitude q11EdgeS002G034082P07AtanReduced q11EdgeS002G034082P07AtanShifted q11EdgeS002G034082P07AtanPositive
    q11EdgeS002G034082P07AtanReduced_exact q11EdgeS002G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07AtanMagnitude = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7876067489062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876067489062499999 rfl
  have hInt7 : (1 : Int) * 7876067489062500000 < (49668528498825393067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41792461009762893066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P07AtanShifted.lo = N3.frac (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca34383a1d42a8a2
  have hBridge24 : q11EdgeS002G034082P07AtanShifted.hi = N3.frac (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd25dc94543a6300
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (40437424575637704291230393283546159453410561089524494263186338583999558232518472348368598402922045432885955756830181282215963115603573308209369349168810322121572579005257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P07AtanShifted.hi) = N3.frac (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (40437424575403099644395643549114694650455833804701821885986531429632573802525832620581186400589735958742937536078411770982977686606452051553777689808121901720921478540471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P07AtanShifted.lo) = N3.frac (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P07AtanPositive.lo = N3.frac (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_872fb2aba8935607
  have hBridge46 : q11EdgeS002G034082P07AtanPositive.hi = N3.frac (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bff909e8b615fdf9
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P07AtanShifted.hi) = q11EdgeS002G034082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P07AtanShifted.lo) = q11EdgeS002G034082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P07AtanValue_exact : atanI q11EdgeS002G034082P07AtanArgument = q11EdgeS002G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P07AtanArgument q11EdgeS002G034082P07AtanMagnitude q11EdgeS002G034082P07AtanPositive q11EdgeS002G034082P07AtanValue
    q11EdgeS002G034082P07AtanMagnitude_exact q11EdgeS002G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07AtanArgument = N3.frac (49668528498825393067) (7876067489062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7876067489062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876067489062499999 rfl
  have hInt7 : (0 : Int) * 7876067489062500000 ≤ (49668528498825393067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49668528498825393067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P07AtanPositive.lo = N3.frac (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_872fb2aba8935607
  have hBridge10 : q11EdgeS002G034082P07AtanPositive.hi = N3.frac (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bff909e8b615fdf9
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1554196133087 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230606407642859570589361250722948655638698586937160504797835646085097560976984198280315883949197936972766257458005342296630949589503884182126760081253107423147272551006208 rfl
  have hInt13 : (363464866482894957015496877710200325914359960916821881258015222637272364796651129573516968486375655311510612776893540369748134531224902127879912388739513899130605848243383 : Int) * 1099511627776 < ((1554196133087 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26525776949568077525078149900654866633201944877867838956131394365325058406122256317753489147935769707726367204602678418021309271247733301981749135514892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P07AtanPositive.lo) = N3.frac (1554196133087) 1099511627776 := root129_rdn_cert (1554196133087 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1554196133089 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 231424761589120343235340582017221437283175831387565711140711613030837679908027705574248943497518258021685752484469903844426893139196685662959334777044448891136250147241983 rfl
  have hInt17 : (363464866483129561663617288367593928957886885204762571246574532450714490945413604503556493585623497058643977863130978414383583083535063488108765342403960406951799494792009 : Int) * 1099511627776 ≤ (1554196133089 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25707423003307304879098818606382084988724700427462632613255427419584939475078749023820429599615448658806872178138116870225365721554931821149174439723551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G034082P07AtanPositive.hi) = N3.frac (1554196133089) 1099511627776 := root129_rup_cert (1554196133089 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P07AtanValue.lo = N3.frac (1554196133087) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P07AtanValue.hi = N3.frac (1554196133089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554196133087 : Int) * 1099511627776 = (1554196133087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P07AtanPositive.lo) = q11EdgeS002G034082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554196133089 : Int) * 1099511627776 = (1554196133089 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P07AtanPositive.hi) = q11EdgeS002G034082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P07 : EV := ⟨⟨((-736580323317 : Rat) / 1099511627776), ((-736580323313 : Rat) / 1099511627776)⟩, ⟨((538548233989 : Rat) / 2199023255552), ((67318529249 : Rat) / 274877906944)⟩, ⟨((1554196133087 : Rat) / 1099511627776), ((1554196133089 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P07AtU_exact : edge q11EdgeS002G034082P07U q11EdgeS002G034082Y = q11EdgeS002G034082P07 := by
  refine q11Edge082_exact q11EdgeS002G034082P07U q11EdgeS002G034082Y q11EdgeS002G034082P07LogArgument q11EdgeS002G034082P07AtanArgument q11EdgeS002G034082P07LogValue q11EdgeS002G034082P07AtanValue q11EdgeS002G034082P07
    q11EdgeS002G034082P07LogArgument_exact q11EdgeS002G034082P07AtanArgument_exact q11EdgeS002G034082P07LogValue_exact q11EdgeS002G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P07U = N3.frac (49668528498825393067) (39365322303305055625) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (39365322303305055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39365322303305055624 rfl
  have hInt18 : (0 : Int) * 39365322303305055625 ≤ (49668528498825393067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49668528498825393067 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P07LogValue.lo = N3.frac (538548233989) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P07LogValue.hi = N3.frac (67318529249) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (538548233989 : Int) * (2199023255552 : Int) = (538548233989 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) = N3.frac (538548233989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67318529249 : Int) * (274877906944 : Int) = (67318529249 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) = N3.frac (67318529249) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P07AtanValue.lo = N3.frac (1554196133087) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P07AtanValue.hi = N3.frac (1554196133089) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((538548233989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660475021563 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1660475021563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49668528498825393067 : Int) * (-1660475021563 : Int) * (86565259207267638589867950080000 : Int) = (-82473350930089574573098775703721 : Int) * 39365322303305055625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82473350930089574573098775703721) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1554196133087 : Int) * (2164131480181690964746698752 : Int) = (612047681771658758343046875 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.lo) = N3.frac (612047681771658758343046875) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82473350930089574573098775703721 : Int) * 2164131480181690964746698752 + (612047681771658758343046875 : Int) * 86565259207267638589867950080000) * (86565259207267638589867950080000 : Int) = (-57991443659223224239376900703721 : Int) * 86565259207267638589867950080000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.lo)) = N3.frac (-57991443659223224239376900703721) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67318529249 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207559377695 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-207559377695) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39365322303305055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2164131480181690964746698752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49668528498825393067 : Int) * (-207559377695 : Int) * (2164131480181690964746698752000 : Int) = (-2061833773248514224690057488113 : Int) * 39365322303305055625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (-2061833773248514224690057488113) (2164131480181690964746698752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1554196133089 : Int) * (2164131480181690964746698752 : Int) = (612047681772446365091953125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.hi) = N3.frac (612047681772446365091953125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2164131480181690964746698752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2164131480181690964746698752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2061833773248514224690057488113 : Int) * 2164131480181690964746698752 + (612047681772446365091953125 : Int) * 2164131480181690964746698752000) * (2164131480181690964746698752000 : Int) = (-1449786091476067859598104363113 : Int) * 2164131480181690964746698752000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.hi)) = N3.frac (-1449786091476067859598104363113) (2164131480181690964746698752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86565259207267638589867950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-736580323317 : Int) * 86565259207267638589867950080000 ≤ (-57991443659223224239376900703721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76387229495685061540219405205504 rfl
  have hInt80 : (-57991443659223224239376900703721 : Int) * 1099511627776 < ((-736580323317 : Int)+1) * 86565259207267638589867950080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10178029711582577049648544874495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.lo))) = N3.frac (-736580323317) 1099511627776 := root129_rdn_cert (-736580323317 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2164131480181690964746698752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-736580323313 : Int)-1) * 2164131480181690964746698752000 < (-1449786091476067859598104363113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379103421807989412017903501311 rfl
  have hInt84 : (-1449786091476067859598104363113 : Int) * 1099511627776 ≤ (-736580323313 : Int) * 2164131480181690964746698752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785028058373701552728795250688 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.hi))) = N3.frac (-736580323313) 1099511627776 := root129_rup_cert (-736580323313 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P07.g.lo = N3.frac (-736580323317) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-736580323317 : Int) * 1099511627776 = (-736580323317 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.lo))) = q11EdgeS002G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P07.g.hi = N3.frac (-736580323313) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-736580323313 : Int) * 1099511627776 = (-736580323313 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P07AtanValue.hi))) = q11EdgeS002G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P07.l.lo = N3.frac (538548233989) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (538548233989 : Int) * 2199023255552 = (538548233989 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.lo) = q11EdgeS002G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P07.l.hi = N3.frac (67318529249) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67318529249 : Int) * 274877906944 = (67318529249 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P07LogValue.hi) = q11EdgeS002G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P07.a.lo = N3.frac (1554196133087) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1554196133087 : Int) * 1099511627776 = (1554196133087 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P07AtanValue.lo = q11EdgeS002G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P07.a.hi = N3.frac (1554196133089) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1554196133089 : Int) * 1099511627776 = (1554196133089 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P07AtanValue.hi = q11EdgeS002G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P07_exact : edge (q11EdgeS002G034082X - pinnedEdge 7) q11EdgeS002G034082Y = q11EdgeS002G034082P07 := by
  rw [q11EdgeS002G034082P07U_exact]
  exact q11EdgeS002G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
