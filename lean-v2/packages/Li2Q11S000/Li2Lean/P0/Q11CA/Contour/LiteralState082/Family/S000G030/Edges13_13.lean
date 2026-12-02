/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082F04U : Rat := ((55270250099998933549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082F04LogArgument : Rat := ((3054984279859416918537021210937317735401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082F04AtanArgument : Rat := ((55270250099998933549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082F04U_exact : q11EdgeS000G030082X + frequencyEdge 4 = q11EdgeS000G030082F04U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 2 + (9 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (55270250099998933549 : Int) * 8004379534691005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G030082X + frequencyEdge 4) = N3.frac (55270250099998933549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082F04U = N3.frac (55270250099998933549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55270250099998933549 : Int) * 8004379534691005000 = (55270250099998933549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X + frequencyEdge 4) = q11EdgeS000G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082F04LogArgument_exact : q11EdgeS000G030082F04U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082F04LogArgument := by
  have hBridge1 : q11EdgeS000G030082F04U = N3.frac (55270250099998933549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55270250099998933549 : Int) * (55270250099998933549 : Int) * (64070091735380189716260827910025000000 : Int) = (3054800546116432123973021210937317735401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082F04U * q11EdgeS000G030082F04U) = N3.frac (3054800546116432123973021210937317735401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04U ^ 2) = (q11EdgeS000G030082F04U * q11EdgeS000G030082F04U) := pow_two q11EdgeS000G030082F04U
  have hBridge8 : (q11EdgeS000G030082F04U ^ 2) = N3.frac (3054800546116432123973021210937317735401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3054800546116432123973021210937317735401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082F04U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082F04LogArgument = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 = (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082F04U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082F04AtanArgument_exact : q11EdgeS000G030082F04U / q11EdgeS000G030082Y = q11EdgeS000G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G030082F04U = N3.frac (55270250099998933549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55270250099998933549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (55270250099998933549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082F04U / q11EdgeS000G030082Y) = N3.frac (55270250099998933549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082F04AtanArgument = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55270250099998933549 : Int) * 428641742000000000 = (55270250099998933549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082F04U / q11EdgeS000G030082Y) = q11EdgeS000G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082F04LogK : Int := 6
def q11EdgeS000G030082F04LogDown : Rat := ((204792239505 : Rat) / 274877906944)
def q11EdgeS000G030082F04LogUp : Rat := ((819168958021 : Rat) / 1099511627776)
def q11EdgeS000G030082F04LogY : Rat := ((-70085667439 : Rat) / 479670146449)
theorem q11EdgeS000G030082F04LogK_exact : logRed q11EdgeS000G030082F04LogArgument = q11EdgeS000G030082F04LogK := by
  have hBridge1 : q11EdgeS000G030082F04LogArgument = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30141170915824092890789078600718575399 : Int) * 3054984279859416918537021210937317735401 + (1437188566932400132404714300647639451422 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082F04LogArgument.num = (3054984279859416918537021210937317735401 : Int) ∧ q11EdgeS000G030082F04LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-30141170915824092890789078600718575399) (1437188566932400132404714300647639451422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3054984279859416918537021210937317735401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3054984279859416918537021210937317735401 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3054984279859416918537021210937317735401 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4100485871064332141840692986241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3054984279859416918537021210937317735401 : Int) * 1 * (4100485871064332141840692986241600000000 : Int) = (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082F04LogArgument / pow2z (6 : Int)) = N3.frac (3054984279859416918537021210937317735401) (4100485871064332141840692986241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4100485871064332141840692986241600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4100485871064332141840692986241599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3054984279859416918537021210937317735401 : Int) * 3 ≤ (4 : Int) * 4100485871064332141840692986241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7236990644679077811751708312154446793797 rfl
  have hBridge42 : (q11EdgeS000G030082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4100485871064332141840692986241600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4100485871064332141840692986241599999999 rfl
  have hInt45 : (2 : Int) * 4100485871064332141840692986241600000000 ≤ (3054984279859416918537021210937317735401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963981097449586471929677660328753206203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 125 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3054984279859416918537021210937317735401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G030082F04LogDown_exact : rdn (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK) = q11EdgeS000G030082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogArgument = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100485871064332141840692986241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3054984279859416918537021210937317735401 : Int) * 1 * (4100485871064332141840692986241600000000 : Int) = (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK) = N3.frac (3054984279859416918537021210937317735401) (4100485871064332141840692986241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4100485871064332141840692986241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819168958020 : Int) * 4100485871064332141840692986241600000000 ≤ (3054984279859416918537021210937317735401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2817599524038861781675209976435570098176 rfl
  have hInt18 : (3054984279859416918537021210937317735401 : Int) * 1099511627776 < ((819168958020 : Int)+1) * 4100485871064332141840692986241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282886347025470360165483009806029901823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK)) = N3.frac (819168958020) 1099511627776 := root129_rdn_cert (819168958020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F04LogDown = N3.frac (204792239505) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819168958020 : Int) * 274877906944 = (204792239505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK)) = q11EdgeS000G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F04LogUp_exact : rup (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK) = q11EdgeS000G030082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogArgument = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100485871064332141840692986241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3054984279859416918537021210937317735401 : Int) * 1 * (4100485871064332141840692986241600000000 : Int) = (3054984279859416918537021210937317735401 : Int) * 64070091735380189716260827910025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK) = N3.frac (3054984279859416918537021210937317735401) (4100485871064332141840692986241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4100485871064332141840692986241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819168958021 : Int)-1) * 4100485871064332141840692986241600000000 < (3054984279859416918537021210937317735401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2817599524038861781675209976435570098175 rfl
  have hInt18 : (3054984279859416918537021210937317735401 : Int) * 1099511627776 ≤ (819168958021 : Int) * 4100485871064332141840692986241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1282886347025470360165483009806029901824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK)) = N3.frac (819168958021) 1099511627776 := root129_rup_cert (819168958021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F04LogUp = N3.frac (819168958021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819168958021 : Int) * 1099511627776 = (819168958021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082F04LogArgument / pow2z q11EdgeS000G030082F04LogK)) = q11EdgeS000G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F04LogY_exact : logCoordinate q11EdgeS000G030082F04LogDown = q11EdgeS000G030082F04LogY := by
  have hBridge1 : q11EdgeS000G030082F04LogDown = N3.frac (204792239505) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204792239505 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70085667439 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082F04LogDown - (1 : Rat)) = N3.frac (-70085667439) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204792239505 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479670146449 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082F04LogDown + (1 : Rat)) = N3.frac (479670146449) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70085667439 : Int) * 274877906944 * (479670146449 : Int) = (-70085667439 : Int) * 274877906944 * (479670146449 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082F04LogDown - (1 : Rat)) / (q11EdgeS000G030082F04LogDown + (1 : Rat))) = N3.frac (-70085667439) (479670146449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082F04LogDown = ((q11EdgeS000G030082F04LogDown - (1 : Rat)) / (q11EdgeS000G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082F04LogDown = N3.frac (-70085667439) (479670146449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt23 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70085667439 : Int) * 479670146449 = (-70085667439 : Int) * 479670146449 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082F04LogDown = q11EdgeS000G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082F04LogH0 : Rat := ((2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628 : Rat) / 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465)
def q11EdgeS000G030082F04LogH1 : Rat := ((3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003 : Rat) / 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465)
def q11EdgeS000G030082F04LogH2 : Rat := ((8571803187947486140088294876665123722365969468035611888705470288608283488 : Rat) / 42204560097879332589245672735480497104563681826915225676752915931926495465)
def q11EdgeS000G030082F04LogH3 : Rat := ((5329444119581648661316092134181248172775195623599 : Rat) / 36686306823862848727509123276499944951203477986293)
def q11EdgeS000G030082F04LogH4 : Rat := ((2575125950361787123774100 : Rat) / 22778261490046105623650499)
def q11EdgeS000G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F04LogP1 : Rat := ((4912000780370104818721 : Rat) / 230083449394405107309601)
def q11EdgeS000G030082F04LogP2 : Rat := ((24127751666356518716615598781600504272075841 : Rat) / 52938393685227775941571606459595880160466779201)
def q11EdgeS000G030082F04LogP3 : Rat := ((118515535013719316850722605209558386390534986315014795195668619361 : Rat) / 12180248224496199881456182607642279106656185231432965563276454814408801)
def q11EdgeS000G030082F04LogP4 : Rat := ((582148400473369765673691496363995507824789694208176224332991277499080977672991255857281 : Rat) / 2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401)
def q11EdgeS000G030082F04LogP5 : Rat := ((2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601 : Rat) / 644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001)
def q11EdgeS000G030082F04LogP6 : Rat := ((14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321 : Rat) / 148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601)
theorem q11EdgeS000G030082F04LogH6_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 6 0 = q11EdgeS000G030082F04LogH6 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082F04LogH5_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 5 1 = q11EdgeS000G030082F04LogH5 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230083449394405107309601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH6)) = q11EdgeS000G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 5 0 q11EdgeS000G030082F04LogH6 q11EdgeS000G030082F04LogH5 q11EdgeS000G030082F04LogH6_exact hBridge32
theorem q11EdgeS000G030082F04LogH4_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 4 2 = q11EdgeS000G030082F04LogH4 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH4 = N3.frac (2575125950361787123774100) (22778261490046105623650499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2530917943338456180405611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (1 : Int) * (2530917943338456180405611 : Int) = (4912000780370104818721 : Int) * 230083449394405107309601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH5) = N3.frac (4912000780370104818721) (2530917943338456180405611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2530917943338456180405611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22778261490046105623650499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2530917943338456180405611 + (4912000780370104818721 : Int) * 9) * (22778261490046105623650499 : Int) = (2575125950361787123774100 : Int) * 9 * 2530917943338456180405611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH5)) = N3.frac (2575125950361787123774100) (22778261490046105623650499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22778261490046105623650499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22778261490046105623650499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575125950361787123774100 : Int) * 22778261490046105623650499 = (2575125950361787123774100 : Int) * 22778261490046105623650499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH5)) = q11EdgeS000G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 4 1 q11EdgeS000G030082F04LogH5 q11EdgeS000G030082F04LogH4 q11EdgeS000G030082F04LogH5_exact hBridge32
theorem q11EdgeS000G030082F04LogH3_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 3 3 = q11EdgeS000G030082F04LogH3 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH3 = N3.frac (5329444119581648661316092134181248172775195623599) (36686306823862848727509123276499944951203477986293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH4 = N3.frac (2575125950361787123774100) (22778261490046105623650499) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22778261490046105623650499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5240900974837549818215589039499992135886211140899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (2575125950361787123774100 : Int) * (5240900974837549818215589039499992135886211140899 : Int) = (12649020677728406157214727811608005269854926100 : Int) * 230083449394405107309601 * 22778261490046105623650499 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH4) = N3.frac (12649020677728406157214727811608005269854926100) (5240900974837549818215589039499992135886211140899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5240900974837549818215589039499992135886211140899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36686306823862848727509123276499944951203477986293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5240900974837549818215589039499992135886211140899 + (12649020677728406157214727811608005269854926100 : Int) * 7) * (36686306823862848727509123276499944951203477986293 : Int) = (5329444119581648661316092134181248172775195623599 : Int) * 7 * 5240900974837549818215589039499992135886211140899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH4)) = N3.frac (5329444119581648661316092134181248172775195623599) (36686306823862848727509123276499944951203477986293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36686306823862848727509123276499944951203477986293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36686306823862848727509123276499944951203477986293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5329444119581648661316092134181248172775195623599 : Int) * 36686306823862848727509123276499944951203477986293 = (5329444119581648661316092134181248172775195623599 : Int) * 36686306823862848727509123276499944951203477986293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH4)) = q11EdgeS000G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 3 2 q11EdgeS000G030082F04LogH4 q11EdgeS000G030082F04LogH3 q11EdgeS000G030082F04LogH4_exact hBridge32
theorem q11EdgeS000G030082F04LogH2_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 2 4 = q11EdgeS000G030082F04LogH2 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH2 = N3.frac (8571803187947486140088294876665123722365969468035611888705470288608283488) (42204560097879332589245672735480497104563681826915225676752915931926495465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH3 = N3.frac (5329444119581648661316092134181248172775195623599) (36686306823862848727509123276499944951203477986293) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36686306823862848727509123276499944951203477986293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8440912019575866517849134547096099420912736365383045135350583186385299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (5329444119581648661316092134181248172775195623599 : Int) * (8440912019575866517849134547096099420912736365383045135350583186385299093 : Int) = (26178233674323924447832065913804860290646620530513350670977420444596879 : Int) * 230083449394405107309601 * 36686306823862848727509123276499944951203477986293 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH3) = N3.frac (26178233674323924447832065913804860290646620530513350670977420444596879) (8440912019575866517849134547096099420912736365383045135350583186385299093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8440912019575866517849134547096099420912736365383045135350583186385299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42204560097879332589245672735480497104563681826915225676752915931926495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8440912019575866517849134547096099420912736365383045135350583186385299093 + (26178233674323924447832065913804860290646620530513350670977420444596879 : Int) * 5) * (42204560097879332589245672735480497104563681826915225676752915931926495465 : Int) = (8571803187947486140088294876665123722365969468035611888705470288608283488 : Int) * 5 * 8440912019575866517849134547096099420912736365383045135350583186385299093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH3)) = N3.frac (8571803187947486140088294876665123722365969468035611888705470288608283488) (42204560097879332589245672735480497104563681826915225676752915931926495465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42204560097879332589245672735480497104563681826915225676752915931926495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42204560097879332589245672735480497104563681826915225676752915931926495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8571803187947486140088294876665123722365969468035611888705470288608283488 : Int) * 42204560097879332589245672735480497104563681826915225676752915931926495465 = (8571803187947486140088294876665123722365969468035611888705470288608283488 : Int) * 42204560097879332589245672735480497104563681826915225676752915931926495465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH3)) = q11EdgeS000G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 2 3 q11EdgeS000G030082F04LogH3 q11EdgeS000G030082F04LogH2 q11EdgeS000G030082F04LogH3_exact hBridge32
theorem q11EdgeS000G030082F04LogH1_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 1 5 = q11EdgeS000G030082F04LogH1 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH1 = N3.frac (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003) (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH2 = N3.frac (8571803187947486140088294876665123722365969468035611888705470288608283488) (42204560097879332589245672735480497104563681826915225676752915931926495465) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42204560097879332589245672735480497104563681826915225676752915931926495465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (8571803187947486140088294876665123722365969468035611888705470288608283488 : Int) * (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) = (42104703948377004184140287952994129909320284140736404528285284189952364116043540951705217578848 : Int) * 230083449394405107309601 * 42204560097879332589245672735480497104563681826915225676752915931926495465 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH2) = N3.frac (42104703948377004184140287952994129909320284140736404528285284189952364116043540951705217578848) (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 + (42104703948377004184140287952994129909320284140736404528285284189952364116043540951705217578848 : Int) * 3) * (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) = (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003 : Int) * 3 * 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH2)) = N3.frac (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003) (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003 : Int) * 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 = (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003 : Int) * 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH2)) = q11EdgeS000G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 1 4 q11EdgeS000G030082F04LogH2 q11EdgeS000G030082F04LogH1 q11EdgeS000G030082F04LogH2_exact hBridge32
theorem q11EdgeS000G030082F04LogH0_exact : hsum (q11EdgeS000G030082F04LogY ^ 2) 0 6 = q11EdgeS000G030082F04LogH0 := by
  have hBridge1 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt2 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge6 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge8 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F04LogH0 = N3.frac (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628) (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F04LogH1 = N3.frac (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003) (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465) := rfl
  have hInt19 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4912000780370104818721 : Int) * (3278961626446226498287589402992388563089234696271203957078000463752738796286681031101276776732003 : Int) * (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) = (16106262067907492685994303789421581848875978621772151807716302233980585920990799651947621617265971991406385161114228163 : Int) * 230083449394405107309601 * 9710570767493548482310347345118183299539743236391402657649145538688359296511912470448714677459465 := rfl
  have hBridge23 : ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH1) = N3.frac (16106262067907492685994303789421581848875978621772151807716302233980585920990799651947621617265971991406385161114228163) (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 + (16106262067907492685994303789421581848875978621772151807716302233980585920990799651947621617265971991406385161114228163 : Int) * 1) * (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) = (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628 : Int) * 1 * 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH1)) = N3.frac (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628) (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628 : Int) * 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 = (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628 : Int) * 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F04LogY ^ 2) * q11EdgeS000G030082F04LogH1)) = q11EdgeS000G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 0 5 q11EdgeS000G030082F04LogH1 q11EdgeS000G030082F04LogH0 q11EdgeS000G030082F04LogH1_exact hBridge32
theorem q11EdgeS000G030082F04LogP0_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F04LogP0 := by
  have hBridge1 : q11EdgeS000G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082F04LogP1_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F04LogP1 := by
  have hBridge1 : q11EdgeS000G030082F04LogP1 = N3.frac (4912000780370104818721) (230083449394405107309601) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4912000780370104818721 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 1 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP0 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4912000780370104818721 : Int) * 230083449394405107309601 = (4912000780370104818721 : Int) * 230083449394405107309601 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP0 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 0 q11EdgeS000G030082F04LogP0 q11EdgeS000G030082F04LogP1 q11EdgeS000G030082F04LogP0_exact hBridge19
theorem q11EdgeS000G030082F04LogP2_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F04LogP2 := by
  have hBridge1 : q11EdgeS000G030082F04LogP2 = N3.frac (24127751666356518716615598781600504272075841) (52938393685227775941571606459595880160466779201) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP1 = N3.frac (4912000780370104818721) (230083449394405107309601) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52938393685227775941571606459595880160466779201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4912000780370104818721 : Int) * (4912000780370104818721 : Int) * (52938393685227775941571606459595880160466779201 : Int) = (24127751666356518716615598781600504272075841 : Int) * 230083449394405107309601 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP1 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (24127751666356518716615598781600504272075841) (52938393685227775941571606459595880160466779201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52938393685227775941571606459595880160466779201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52938393685227775941571606459595880160466779201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24127751666356518716615598781600504272075841 : Int) * 52938393685227775941571606459595880160466779201 = (24127751666356518716615598781600504272075841 : Int) * 52938393685227775941571606459595880160466779201 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP1 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 1 q11EdgeS000G030082F04LogP1 q11EdgeS000G030082F04LogP2 q11EdgeS000G030082F04LogP1_exact hBridge19
theorem q11EdgeS000G030082F04LogP3_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F04LogP3 := by
  have hBridge1 : q11EdgeS000G030082F04LogP3 = N3.frac (118515535013719316850722605209558386390534986315014795195668619361) (12180248224496199881456182607642279106656185231432965563276454814408801) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP2 = N3.frac (24127751666356518716615598781600504272075841) (52938393685227775941571606459595880160466779201) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (52938393685227775941571606459595880160466779201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12180248224496199881456182607642279106656185231432965563276454814408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24127751666356518716615598781600504272075841 : Int) * (4912000780370104818721 : Int) * (12180248224496199881456182607642279106656185231432965563276454814408801 : Int) = (118515535013719316850722605209558386390534986315014795195668619361 : Int) * 52938393685227775941571606459595880160466779201 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP2 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (118515535013719316850722605209558386390534986315014795195668619361) (12180248224496199881456182607642279106656185231432965563276454814408801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12180248224496199881456182607642279106656185231432965563276454814408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12180248224496199881456182607642279106656185231432965563276454814408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118515535013719316850722605209558386390534986315014795195668619361 : Int) * 12180248224496199881456182607642279106656185231432965563276454814408801 = (118515535013719316850722605209558386390534986315014795195668619361 : Int) * 12180248224496199881456182607642279106656185231432965563276454814408801 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP2 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 2 q11EdgeS000G030082F04LogP2 q11EdgeS000G030082F04LogP3 q11EdgeS000G030082F04LogP2_exact hBridge19
theorem q11EdgeS000G030082F04LogP4_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F04LogP4 := by
  have hBridge1 : q11EdgeS000G030082F04LogP4 = N3.frac (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281) (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP3 = N3.frac (118515535013719316850722605209558386390534986315014795195668619361) (12180248224496199881456182607642279106656185231432965563276454814408801) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (12180248224496199881456182607642279106656185231432965563276454814408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118515535013719316850722605209558386390534986315014795195668619361 : Int) * (4912000780370104818721 : Int) * (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 : Int) = (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281 : Int) * 12180248224496199881456182607642279106656185231432965563276454814408801 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP3 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281) (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281 : Int) * 2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 = (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281 : Int) * 2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP3 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 3 q11EdgeS000G030082F04LogP3 q11EdgeS000G030082F04LogP4 q11EdgeS000G030082F04LogP3_exact hBridge19
theorem q11EdgeS000G030082F04LogP5_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F04LogP5 := by
  have hBridge1 : q11EdgeS000G030082F04LogP5 = N3.frac (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601) (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP4 = N3.frac (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281) (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582148400473369765673691496363995507824789694208176224332991277499080977672991255857281 : Int) * (4912000780370104818721 : Int) * (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 : Int) = (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601 : Int) * 2802473525972164064158830402631510331757501655524214331211874614340074833048170987142486198401 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP4 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601) (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601 : Int) * 644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 = (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601 : Int) * 644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP4 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 4 q11EdgeS000G030082F04LogP4 q11EdgeS000G030082F04LogP5 q11EdgeS000G030082F04LogP4_exact hBridge19
theorem q11EdgeS000G030082F04LogP6_exact : (q11EdgeS000G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F04LogP6 := by
  have hBridge1 : q11EdgeS000G030082F04LogP6 = N3.frac (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321) (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601) := rfl
  have hBridge2 : q11EdgeS000G030082F04LogP5 = N3.frac (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601) (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001) := rfl
  have hBridge3 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hInt4 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge8 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge10 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge9.trans hBridge8
  have hInt11 : (644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2859513397416400586443506483331976938052538869341275223105974219951466177511367205189905717846057113952957601 : Int) * (4912000780370104818721 : Int) * (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 : Int) = (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321 : Int) * 644802775692176457618888235704142909582272177979762305062615625467414404602730905254150401687775044165670503418148001 * 230083449394405107309601 := rfl
  have hBridge15 : (q11EdgeS000G030082F04LogP5 * (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321) (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321 : Int) * 148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 = (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321 : Int) * 148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 := rfl
  have hBridge19 : (q11EdgeS000G030082F04LogP5 * (q11EdgeS000G030082F04LogY ^ 2)) = q11EdgeS000G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04LogY ^ 2) 5 q11EdgeS000G030082F04LogP5 q11EdgeS000G030082F04LogP6 q11EdgeS000G030082F04LogP5_exact hBridge19
def q11EdgeS000G030082F04LogPositive : QI := ⟨((1062279981091 : Rat) / 274877906944), ((4249119924429 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F04LogPositive_exact : logPos q11EdgeS000G030082F04LogArgument q11EdgeS000G030082F04LogK = q11EdgeS000G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082F04LogArgument q11EdgeS000G030082F04LogK q11EdgeS000G030082F04LogDown q11EdgeS000G030082F04LogUp q11EdgeS000G030082F04LogY q11EdgeS000G030082F04LogH0 q11EdgeS000G030082F04LogP6 q11EdgeS000G030082F04LogPositive
    q11EdgeS000G030082F04LogDown_exact q11EdgeS000G030082F04LogUp_exact q11EdgeS000G030082F04LogY_exact q11EdgeS000G030082F04LogH0_exact q11EdgeS000G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04LogDown = N3.frac (204792239505) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082F04LogUp = N3.frac (819168958021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F04LogY = N3.frac (-70085667439) (479670146449) := rfl
  have hBridge7 : q11EdgeS000G030082F04LogH0 = N3.frac (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628) (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465) := rfl
  have hBridge8 : q11EdgeS000G030082F04LogP6 = N3.frac (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321) (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204792239505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204792239504 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479670146449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479670146448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70085667439 : Int) * 1 < (0 : Int) * 479670146449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70085667438 rfl
  have hBridge16 : q11EdgeS000G030082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082F04LogY) = N3.frac (70085667439) (479670146449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70085667439) (479670146449))
  have hInt18 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70085667439 : Int) * (2250347879841298918335442040504276763551449075321648538849679444478571497869453386357578763465406500025454679504997051628 : Int) * (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) = (-157717133128616008088248210297842309107482096459537121451058905157479426761462607072969644753485323141732961702553552499075521540692 : Int) * 479670146449 * 2234241617773391425649447736714855181702573096699876387041963142244590911948462586705631141848140528034048294343882823465 := rfl
  have hBridge22 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0) = N3.frac (-157717133128616008088248210297842309107482096459537121451058905157479426761462607072969644753485323141732961702553552499075521540692) (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-157717133128616008088248210297842309107482096459537121451058905157479426761462607072969644753485323141732961702553552499075521540692 : Int) * (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) = (-315434266257232016176496420595684618214964192919074242902117810314958853522925214145939289506970646283465923405107104998151043081384 : Int) * 1 * 1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) = N3.frac (-315434266257232016176496420595684618214964192919074242902117810314958853522925214145939289506970646283465923405107104998151043081384) (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71163117908463322014580124358829087986447959836780098575488888787438128879325639089377226274744278864520519049338155619072812601216256537489237949408849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70085667439 : Int) * (14045932039588129352984029040859719775777252139905149527102578362192098845326690941805244300579966929743972962163100592639904048321 : Int) * (71163117908463322014580124358829087986447959836780098575488888787438128879325639089377226274744278864520519049338155619072812601216256537489237949408849 : Int) = (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 479670146449 * 148358446810342829625957571803466247504783453225651295957809008406334890195316165020785488243438845667114912223041623338649730605003146257601 := rfl
  have hBridge32 : ((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) = N3.frac (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919) (71163117908463322014580124358829087986447959836780098575488888787438128879325639089377226274744278864520519049338155619072812601216256537489237949408849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479670146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70085667439 : Int) * (-70085667439 : Int) * (230083449394405107309601 : Int) = (4912000780370104818721 : Int) * 479670146449 * 479670146449 := rfl
  have hBridge37 : (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) = N3.frac (4912000780370104818721) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082F04LogY ^ 2) = (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogY) := pow_two q11EdgeS000G030082F04LogY
  have hBridge39 : (q11EdgeS000G030082F04LogY ^ 2) = N3.frac (4912000780370104818721) (230083449394405107309601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230083449394405107309601 - (4912000780370104818721 : Int) * 1) * (230083449394405107309601 : Int) = (225171448614035002490880 : Int) * 1 * 230083449394405107309601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2)) = N3.frac (225171448614035002490880) (230083449394405107309601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (71163117908463322014580124358829087986447959836780098575488888787438128879325639089377226274744278864520519049338155619072812601216256537489237949408849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230083449394405107309601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69643872210348185725070696435035856351781316254207899655036809127059216339725888880423896666896001018605429042743053417840348491077166367375088544645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225171448614035002490880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 230083449394405107309601 * (69643872210348185725070696435035856351781316254207899655036809127059216339725888880423896666896001018605429042743053417840348491077166367375088544645120 : Int) = (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 71163117908463322014580124358829087986447959836780098575488888787438128879325639089377226274744278864520519049338155619072812601216256537489237949408849 * (225171448614035002490880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))) = N3.frac (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919) (69643872210348185725070696435035856351781316254207899655036809127059216339725888880423896666896001018605429042743053417840348491077166367375088544645120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69643872210348185725070696435035856351781316254207899655036809127059216339725888880423896666896001018605429042743053417840348491077166367375088544645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * (34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 : Int) = (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 1 * 69643872210348185725070696435035856351781316254207899655036809127059216339725888880423896666896001018605429042743053417840348491077166367375088544645120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2)))) = N3.frac (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919) (34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G030082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G030082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819168958021 : Int) * 274877906944 - (204792239505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819168958020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204792239505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (819168958020 : Int) = (1 : Int) * 1099511627776 * (204792239505 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) / q11EdgeS000G030082F04LogDown) = N3.frac (1) (819168958020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-315434266257232016176496420595684618214964192919074242902117810314958853522925214145939289506970646283465923405107104998151043081384 : Int) * 34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 - (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785) * (1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480 : Int) = (-338222812773657973225929777578610893891956369687308653194155000240197768264623473662022446804854329609928765946796290988432332541969652166427417615880079 : Int) * 1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 * 34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) = N3.frac (-338222812773657973225929777578610893891956369687308653194155000240197768264623473662022446804854329609928765946796290988432332541969652166427417615880079) (1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-338222812773657973225929777578610893891956369687308653194155000240197768264623473662022446804854329609928765946796290988432332541969652166427417615880079 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480) * (109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000 : Int) = (423512372984739226167091646317741748746225296766092633721019971202570029773135805419515861388800534120218423042989197346234046189830743489066347502650767318828364348321 : Int) * 1149123891470745064463666491178091629804391718194430344308107350596477069605477166526994295003784016806989579205260381394365750102773245061688960986644480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogK : Rat) * L2.lo)) = N3.frac (423512372984739226167091646317741748746225296766092633721019971202570029773135805419515861388800534120218423042989197346234046189830743489066347502650767318828364348321) (109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-315434266257232016176496420595684618214964192919074242902117810314958853522925214145939289506970646283465923405107104998151043081384 : Int) * 34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 + (984418521797368616365352901636012462855856141218643410760079424332032730706982360657696054356597717063653966440770798212864126211495392319919 : Int) * 1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785) * (229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896 : Int) = (-67644562541737270157460689779699520476795909427764429574744907026006505251741862687072322200289278004478663324119025840668291971984123967293744344553085 : Int) * 1071699003999813346436671490805986179161099742454157145172615466348923141312413512905487450263272659600424135406268932298752163625785 * 34821936105174092862535348217517928175890658127103949827518404563529608169862944440211948333448000509302714521371526708920174245538583183687544272322560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) = N3.frac (-67644562541737270157460689779699520476795909427764429574744907026006505251741862687072322200289278004478663324119025840668291971984123967293744344553085) (229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819168958020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67644562541737270157460689779699520476795909427764429574744907026006505251741862687072322200289278004478663324119025840668291971984123967293744344553085 : Int) * 819168958020 + (1 : Int) * 229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896) * (164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640 : Int) = (-48317544672469079786558017749557352299725741005876908956796691294809605184593742423641943229028067470940250884284647863256170424065765668311553993817543 : Int) * 229824778294149012892733298235618325960878343638886068861621470119295413921095433305398859000756803361397915841052076278873150020554649012337792197328896 * 819168958020 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) / q11EdgeS000G030082F04LogDown)) = N3.frac (-48317544672469079786558017749557352299725741005876908956796691294809605184593742423641943229028067470940250884284647863256170424065765668311553993817543) (164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48317544672469079786558017749557352299725741005876908956796691294809605184593742423641943229028067470940250884284647863256170424065765668311553993817543 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640) * (15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000 : Int) = (60501767570152740518035361398605041742513895707965065210096180571457424564801249147631104950707569244506434129089367267223469723622737225457941847517411741412678357737 : Int) * 164160555924392152066238070168298804257770245456347192044015335799496724229353880932427756429112002400998511315037197342052250014681892151669851569520640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) / q11EdgeS000G030082F04LogDown)) + ((q11EdgeS000G030082F04LogK : Rat) * L2.hi)) = N3.frac (60501767570152740518035361398605041742513895707965065210096180571457424564801249147631104950707569244506434129089367267223469723622737225457941847517411741412678357737) (15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249119924364 : Int) * 109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000 ≤ (423512372984739226167091646317741748746225296766092633721019971202570029773135805419515861388800534120218423042989197346234046189830743489066347502650767318828364348321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74347707247222141732327653924423478196984772598454832583252832953135930295852933230617487758196776725306168712958131951988772467638124988474580908398057782028162564096 rfl
  have hInt115 : (423512372984739226167091646317741748746225296766092633721019971202570029773135805419515861388800534120218423042989197346234046189830743489066347502650767318828364348321 : Int) * 1099511627776 < ((4249119924364 : Int)+1) * 109588994166445261427275323026475108128012821025317224913416609820983607254550663616847447872522737198542554779554403438030791292455029016655822848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35241286919223119694947669102051629931028048426862392330163776867847676958697730386229960114325960473236386066596271486042018824816904028181241939601942217971837435903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogK : Rat) * L2.lo))) = N3.frac (4249119924364) 1099511627776 := root129_rdn_cert (4249119924364 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249119924429 : Int)-1) * 15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000 < (60501767570152740518035361398605041742513895707965065210096180571457424564801249147631104950707569244506434129089367267223469723622737225457941847517411741412678357737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2930558609149126022208323156885700033623606434344077383889072770614366127712045622188494022526106888620125684481499523438169082094814479201635311068770879335313702911 rfl
  have hInt119 : (60501767570152740518035361398605041742513895707965065210096180571457424564801249147631104950707569244506434129089367267223469723622737225457941847517411741412678357737 : Int) * 1099511627776 ≤ (4249119924429 : Int) * 15655570595206465918182189003782158304001831575045317844773801402997658179221523373835349696074676742648936397079200491147255898922147002379403264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12725011986057339895973865846896458270378225140701240460884728632383292051509477751646855673548569854028810712597700967709086816827332523177767952931229120664686297088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) / q11EdgeS000G030082F04LogDown)) + ((q11EdgeS000G030082F04LogK : Rat) * L2.hi))) = N3.frac (4249119924429) 1099511627776 := root129_rup_cert (4249119924429 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082F04LogPositive.lo = N3.frac (1062279981091) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G030082F04LogPositive.hi = N3.frac (4249119924429) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249119924364 : Int) * 274877906944 = (1062279981091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogK : Rat) * L2.lo))) = q11EdgeS000G030082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249119924429 : Int) * 1099511627776 = (4249119924429 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082F04LogY * q11EdgeS000G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F04LogY) * q11EdgeS000G030082F04LogP6) / ((1 : Rat) - (q11EdgeS000G030082F04LogY ^ 2))))) + ((q11EdgeS000G030082F04LogUp - q11EdgeS000G030082F04LogDown) / q11EdgeS000G030082F04LogDown)) + ((q11EdgeS000G030082F04LogK : Rat) * L2.hi))) = q11EdgeS000G030082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082F04LogValue : QI := ⟨((1062279981091 : Rat) / 274877906944), ((4249119924429 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F04LogValue_exact : logI q11EdgeS000G030082F04LogArgument = q11EdgeS000G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082F04LogArgument q11EdgeS000G030082F04LogK q11EdgeS000G030082F04LogPositive q11EdgeS000G030082F04LogValue q11EdgeS000G030082F04LogK_exact q11EdgeS000G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04LogArgument = N3.frac (3054984279859416918537021210937317735401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (3054984279859416918537021210937317735401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3054984279859416918537021210937317735400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F04LogPositive.lo = N3.frac (1062279981091) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G030082F04LogPositive.hi = N3.frac (4249119924429) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082F04LogValue.lo = N3.frac (1062279981091) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G030082F04LogValue.hi = N3.frac (4249119924429) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1062279981091 : Int) * 274877906944 = (1062279981091 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G030082F04LogPositive.lo = q11EdgeS000G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249119924429 : Int) * 1099511627776 = (4249119924429 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082F04LogPositive.hi = q11EdgeS000G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082F04AtanMagnitude : Rat := ((55270250099998933549 : Rat) / 428641742000000000)
def q11EdgeS000G030082F04AtanReduced : Rat := ((428641742000000000 : Rat) / 55270250099998933549)
def q11EdgeS000G030082F04AtanRatio : Rat := ((428641742000000000 : Rat) / 55270250099998933549)
def q11EdgeS000G030082F04AtanDown : Rat := ((532945593 : Rat) / 68719476736)
def q11EdgeS000G030082F04AtanUp : Rat := ((8527129489 : Rat) / 1099511627776)
def q11EdgeS000G030082F04AtanIndex : Nat := 0
theorem q11EdgeS000G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082F04AtanArgument = q11EdgeS000G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082F04AtanArgument = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (55270250099998933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55270250099998933549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082F04AtanMagnitude = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55270250099998933549 : Int) * 428641742000000000 = (55270250099998933549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082F04AtanArgument = q11EdgeS000G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082F04AtanMagnitude = q11EdgeS000G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G030082F04AtanMagnitude = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (55270250099998933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54841608357998933548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (55270250099998933549 : Int) = (428641742000000000 : Int) * 1 * (55270250099998933549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082F04AtanMagnitude) = N3.frac (428641742000000000) (55270250099998933549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082F04AtanReduced = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hInt14 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 55270250099998933549 = (428641742000000000 : Int) * 55270250099998933549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082F04AtanMagnitude) = q11EdgeS000G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082F04AtanIndex_exact : atIdx q11EdgeS000G030082F04AtanReduced = q11EdgeS000G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G030082F04AtanReduced = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (55270250099998933549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55270250099998933548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 55270250099998933549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51841116163998933548 rfl
  have hBridge13 : q11EdgeS000G030082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082F04AtanIndex]
theorem q11EdgeS000G030082F04AtanRatio_exact : (q11EdgeS000G030082F04AtanReduced - (q11EdgeS000G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082F04AtanReduced * ((q11EdgeS000G030082F04AtanIndex : Rat) / 4)) = q11EdgeS000G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G030082F04AtanReduced = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 55270250099998933549) * (55270250099998933549 : Int) = (428641742000000000 : Int) * 55270250099998933549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082F04AtanReduced - ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (55270250099998933549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55270250099998933549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082F04AtanReduced * ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082F04AtanReduced * ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (55270250099998933549 : Int) = (428641742000000000 : Int) * 55270250099998933549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F04AtanReduced - ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F04AtanReduced * ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (55270250099998933549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082F04AtanRatio = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hInt35 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55270250099998933549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 55270250099998933549 = (428641742000000000 : Int) * 55270250099998933549 := rfl
  have hBridge38 : ((q11EdgeS000G030082F04AtanReduced - ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F04AtanReduced * ((q11EdgeS000G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082F04AtanDown_exact : rdn q11EdgeS000G030082F04AtanRatio = q11EdgeS000G030082F04AtanDown := by
  have hBridge1 : q11EdgeS000G030082F04AtanRatio = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hInt2 : 0 < (55270250099998933549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8527129488 : Int) * 55270250099998933549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42324370757769607088 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((8527129488 : Int)+1) * 55270250099998933549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12945879342229326460 rfl
  have hBridge5 : (rdn q11EdgeS000G030082F04AtanRatio) = N3.frac (8527129488) 1099511627776 := root129_rdn_cert (8527129488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8527129488 : Int) * 68719476736 = (532945593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082F04AtanRatio) = q11EdgeS000G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082F04AtanUp_exact : rup q11EdgeS000G030082F04AtanRatio = q11EdgeS000G030082F04AtanUp := by
  have hBridge1 : q11EdgeS000G030082F04AtanRatio = N3.frac (428641742000000000) (55270250099998933549) := rfl
  have hInt2 : 0 < (55270250099998933549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8527129489 : Int)-1) * 55270250099998933549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42324370757769607087 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (8527129489 : Int) * 55270250099998933549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12945879342229326461 rfl
  have hBridge5 : (rup q11EdgeS000G030082F04AtanRatio) = N3.frac (8527129489) 1099511627776 := root129_rup_cert (8527129489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F04AtanUp = N3.frac (8527129489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8527129489 : Int) * 1099511627776 = (8527129489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082F04AtanRatio) = q11EdgeS000G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082F04AtanH0 : Rat := ((904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G030082F04AtanH1 : Rat := ((191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G030082F04AtanH2 : Rat := ((8108698099106142154846157321072907058758967635431274689963296744877 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G030082F04AtanH3 : Rat := ((245296722194731028854121775475226551884732071 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G030082F04AtanH4 : Rat := ((51943475032520214255815 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F04AtanP1 : Rat := ((284031005098121649 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G030082F04AtanP2 : Rat := ((80673611857049206165082348002479201 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G030082F04AtanP3 : Rat := ((22913807060653430187720155593962756158422120290322449 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G030082F04AtanP4 : Rat := ((6508231650061830266574652039635094781662774119140460644494042437598401 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G030082F04AtanP5 : Rat := ((1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G030082F04AtanP6 : Rat := ((525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G030082F04AtanH6_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 6 0 = q11EdgeS000G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082F04AtanH5_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 5 1 = q11EdgeS000G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-284031005098121649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH6)) = q11EdgeS000G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 5 0 q11EdgeS000G030082F04AtanH6 q11EdgeS000G030082F04AtanH5 q11EdgeS000G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_794a7b5bed2f9be0 : q11EdgeS000G030082F04AtanH4 = N3.frac (51943475032520214255815) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanH4_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 4 2 = q11EdgeS000G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH4 = N3.frac (51943475032520214255815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_794a7b5bed2f9be0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-284031005098121649 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-284031005098121649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH5) = N3.frac (-284031005098121649) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-284031005098121649 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51943475032520214255815 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH5)) = N3.frac (51943475032520214255815) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51943475032520214255815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51943475032520214255815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH5)) = q11EdgeS000G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 4 1 q11EdgeS000G030082F04AtanH5 q11EdgeS000G030082F04AtanH4 q11EdgeS000G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9434d42d993cca8 : q11EdgeS000G030082F04AtanH3 = N3.frac (245296722194731028854121775475226551884732071) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanH3_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 3 3 = q11EdgeS000G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH3 = N3.frac (245296722194731028854121775475226551884732071) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b9434d42d993cca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH4 = N3.frac (51943475032520214255815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_794a7b5bed2f9be0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-284031005098121649 : Int) * (51943475032520214255815 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-1639284157975100395875074843632097293215 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH4) = N3.frac (-1639284157975100395875074843632097293215) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-1639284157975100395875074843632097293215 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245296722194731028854121775475226551884732071 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH4)) = N3.frac (245296722194731028854121775475226551884732071) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245296722194731028854121775475226551884732071 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245296722194731028854121775475226551884732071 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH4)) = q11EdgeS000G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 3 2 q11EdgeS000G030082F04AtanH4 q11EdgeS000G030082F04AtanH3 q11EdgeS000G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f6796543d80e9069 : q11EdgeS000G030082F04AtanH2 = N3.frac (8108698099106142154846157321072907058758967635431274689963296744877) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanH2_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 2 4 = q11EdgeS000G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH2 = N3.frac (8108698099106142154846157321072907058758967635431274689963296744877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f6796543d80e9069
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH3 = N3.frac (245296722194731028854121775475226551884732071) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b9434d42d993cca8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-284031005098121649 : Int) * (245296722194731028854121775475226551884732071 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-69671874552244178706162113943245959190942082201375323729705079 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH3) = N3.frac (-69671874552244178706162113943245959190942082201375323729705079) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-69671874552244178706162113943245959190942082201375323729705079 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108698099106142154846157321072907058758967635431274689963296744877 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH3)) = N3.frac (8108698099106142154846157321072907058758967635431274689963296744877) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108698099106142154846157321072907058758967635431274689963296744877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108698099106142154846157321072907058758967635431274689963296744877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH3)) = q11EdgeS000G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 2 3 q11EdgeS000G030082F04AtanH3 q11EdgeS000G030082F04AtanH2 q11EdgeS000G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_033fa6e037b6451b : q11EdgeS000G030082F04AtanH1 = N3.frac (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanH1_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 1 5 = q11EdgeS000G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH1 = N3.frac (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_033fa6e037b6451b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH2 = N3.frac (8108698099106142154846157321072907058758967635431274689963296744877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f6796543d80e9069
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-284031005098121649 : Int) * (8108698099106142154846157321072907058758967635431274689963296744877 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-2303121671126345986641279778554363767827999720083188356547486086311805337468663542173 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH2) = N3.frac (-2303121671126345986641279778554363767827999720083188356547486086311805337468663542173) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-2303121671126345986641279778554363767827999720083188356547486086311805337468663542173 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH2)) = N3.frac (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH2)) = q11EdgeS000G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 1 4 q11EdgeS000G030082F04AtanH2 q11EdgeS000G030082F04AtanH1 q11EdgeS000G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3764855f1359c1e : q11EdgeS000G030082F04AtanH0 = N3.frac (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanH0_exact : hsum (-q11EdgeS000G030082F04AtanDown ^ 2) 0 6 = q11EdgeS000G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge8 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (-284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F04AtanH0 = N3.frac (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b3764855f1359c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F04AtanH1 = N3.frac (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_033fa6e037b6451b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-284031005098121649 : Int) * (191462536652754478191862241697190360347372134057818621649508988645607470933812943589600041 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-18127098908039270092392141707708648420647044389875105941742340100234133603689486834835901025275580091129203 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH1) = N3.frac (-18127098908039270092392141707708648420647044389875105941742340100234133603689486834835901025275580091129203) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-18127098908039270092392141707708648420647044389875105941742340100234133603689486834835901025275580091129203 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH1)) = N3.frac (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F04AtanDown ^ 2)) * q11EdgeS000G030082F04AtanH1)) = q11EdgeS000G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F04AtanDown ^ 2) 0 5 q11EdgeS000G030082F04AtanH1 q11EdgeS000G030082F04AtanH0 q11EdgeS000G030082F04AtanH1_exact hBridge33
theorem q11EdgeS000G030082F04AtanP0_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41ff74b8b1dff113 : q11EdgeS000G030082F04AtanP1 = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP1_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP1 = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_41ff74b8b1dff113
  have hBridge2 : q11EdgeS000G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP0 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284031005098121649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (284031005098121649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP0 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 0 q11EdgeS000G030082F04AtanP0 q11EdgeS000G030082F04AtanP1 q11EdgeS000G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df6cadd05a91c047 : q11EdgeS000G030082F04AtanP2 = N3.frac (80673611857049206165082348002479201) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP2_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP2 = N3.frac (80673611857049206165082348002479201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_df6cadd05a91c047
  have hBridge2 : q11EdgeS000G030082F04AtanP1 = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_41ff74b8b1dff113
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284031005098121649 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (80673611857049206165082348002479201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP1 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (80673611857049206165082348002479201) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80673611857049206165082348002479201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (80673611857049206165082348002479201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP1 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 1 q11EdgeS000G030082F04AtanP1 q11EdgeS000G030082F04AtanP2 q11EdgeS000G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eec7ca15f3af1c66 : q11EdgeS000G030082F04AtanP3 = N3.frac (22913807060653430187720155593962756158422120290322449) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP3_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP3 = N3.frac (22913807060653430187720155593962756158422120290322449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_eec7ca15f3af1c66
  have hBridge2 : q11EdgeS000G030082F04AtanP2 = N3.frac (80673611857049206165082348002479201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_df6cadd05a91c047
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80673611857049206165082348002479201 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (22913807060653430187720155593962756158422120290322449 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP2 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (22913807060653430187720155593962756158422120290322449) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22913807060653430187720155593962756158422120290322449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (22913807060653430187720155593962756158422120290322449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP2 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 2 q11EdgeS000G030082F04AtanP2 q11EdgeS000G030082F04AtanP3 q11EdgeS000G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62a16d249aa2342f : q11EdgeS000G030082F04AtanP4 = N3.frac (6508231650061830266574652039635094781662774119140460644494042437598401) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP4_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP4 = N3.frac (6508231650061830266574652039635094781662774119140460644494042437598401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_62a16d249aa2342f
  have hBridge2 : q11EdgeS000G030082F04AtanP3 = N3.frac (22913807060653430187720155593962756158422120290322449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_eec7ca15f3af1c66
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22913807060653430187720155593962756158422120290322449 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (6508231650061830266574652039635094781662774119140460644494042437598401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP3 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (6508231650061830266574652039635094781662774119140460644494042437598401) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6508231650061830266574652039635094781662774119140460644494042437598401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (6508231650061830266574652039635094781662774119140460644494042437598401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP3 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 3 q11EdgeS000G030082F04AtanP3 q11EdgeS000G030082F04AtanP4 q11EdgeS000G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f56c5ce2155bff37 : q11EdgeS000G030082F04AtanP5 = N3.frac (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP5_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP5 = N3.frac (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f56c5ce2155bff37
  have hBridge2 : q11EdgeS000G030082F04AtanP4 = N3.frac (6508231650061830266574652039635094781662774119140460644494042437598401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_62a16d249aa2342f
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6508231650061830266574652039635094781662774119140460644494042437598401 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP4 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP4 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 4 q11EdgeS000G030082F04AtanP4 q11EdgeS000G030082F04AtanP5 q11EdgeS000G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb06e8c002b5eba0 : q11EdgeS000G030082F04AtanP6 = N3.frac (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanP6_exact : (q11EdgeS000G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G030082F04AtanP6 = N3.frac (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_fb06e8c002b5eba0
  have hBridge2 : q11EdgeS000G030082F04AtanP5 = N3.frac (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f56c5ce2155bff37
  have hBridge3 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532945593 : Int) * (532945593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (284031005098121649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F04AtanDown ^ 2) = (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanDown) := pow_two q11EdgeS000G030082F04AtanDown
  have hBridge10 : (q11EdgeS000G030082F04AtanDown ^ 2) = N3.frac (284031005098121649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1848539576978468384332674064057270243836142162395501131503175051121081837076139705883249 : Int) * (284031005098121649 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F04AtanP5 * (q11EdgeS000G030082F04AtanDown ^ 2)) = N3.frac (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F04AtanP5 * (q11EdgeS000G030082F04AtanDown ^ 2)) = q11EdgeS000G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F04AtanDown ^ 2) 5 q11EdgeS000G030082F04AtanP5 q11EdgeS000G030082F04AtanP6 q11EdgeS000G030082F04AtanP5_exact hBridge19
def q11EdgeS000G030082F04AtanSeries : QI := ⟨((29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Rat) / (5005 * 2 ^ 468)), ((29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G030082F04AtanShifted : QI := ⟨((29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Rat) / (5005 * 2 ^ 468)), ((29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G030082F04AtanPositive : QI := ⟨((113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Rat) / (95462799072265625 * 2 ^ 468)), ((113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G030082F04AtanValue : QI := ⟨((214822733455 : Rat) / 137438953472), ((859290933821 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6860191a12438427 : q11EdgeS000G030082F04AtanSeries.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d5c139a455259e3 : q11EdgeS000G030082F04AtanSeries.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanSeries_exact : atser q11EdgeS000G030082F04AtanRatio = q11EdgeS000G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082F04AtanRatio q11EdgeS000G030082F04AtanDown q11EdgeS000G030082F04AtanUp q11EdgeS000G030082F04AtanH0 q11EdgeS000G030082F04AtanP6 q11EdgeS000G030082F04AtanSeries
    q11EdgeS000G030082F04AtanDown_exact q11EdgeS000G030082F04AtanUp_exact q11EdgeS000G030082F04AtanH0_exact q11EdgeS000G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04AtanDown = N3.frac (532945593) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G030082F04AtanUp = N3.frac (8527129489) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F04AtanH0 = N3.frac (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b3764855f1359c1e
  have hBridge7 : q11EdgeS000G030082F04AtanP6 = N3.frac (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_fb06e8c002b5eba0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (532945593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532945593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (532945593 : Int) * (904170767269017753467357637622187046891217134285313275116365281699800240535520561246689278477110675087203836557 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (481873825735451657149188722325635585662358522123446914597663439060112087173745643077309636804725885660980175385745443301 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) = N3.frac (481873825735451657149188722325635585662358522123446914597663439060112087173745643077309636804725885660980175385745443301) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (532945593 : Int) * (525042554012850990097625424116708588658205500471901748632156331665304635623642070700283792630884393357601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) = N3.frac (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat)) = N3.frac (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((481873825735451657149188722325635585662358522123446914597663439060112087173745643077309636804725885660980175385745443301 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) - ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat))) = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((481873825735451657149188722325635585662358522123446914597663439060112087173745643077309636804725885660980175385745443301 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (279819115298613400538216109547755759990640404764859457262501495048070456558090848189110671131955713132411926002393 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (29582602447128447223115705522848771101523698053370608040096510582728913064899878847185786255987436564147757957371740080996339456577424667377753 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) + ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat))) = N3.frac (29582602447128447223115705522848771101523698053370608040096510582728913064899878847185786255987436564147757957371740080996339456577424667377753) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8527129489 : Int) * 68719476736 - (532945593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G030082F04AtanUp - q11EdgeS000G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((29582602447128447223115705522848771101523698053370608040096510582728913064899878847185786255987436564147757957371740080996339456577424667377753 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) + ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F04AtanUp - q11EdgeS000G030082F04AtanDown)) = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082F04AtanSeries.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6860191a12438427
  have hBridge52 : q11EdgeS000G030082F04AtanSeries.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d5c139a455259e3
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) - ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat))) = q11EdgeS000G030082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanH0) + ((q11EdgeS000G030082F04AtanDown * q11EdgeS000G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F04AtanUp - q11EdgeS000G030082F04AtanDown)) = q11EdgeS000G030082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b46235dba11438c : q11EdgeS000G030082F04AtanShifted.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57ce6b6a5c00fc2a : q11EdgeS000G030082F04AtanShifted.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanShifted_exact : atanS q11EdgeS000G030082F04AtanReduced = q11EdgeS000G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082F04AtanReduced q11EdgeS000G030082F04AtanRatio q11EdgeS000G030082F04AtanIndex q11EdgeS000G030082F04AtanSeries q11EdgeS000G030082F04AtanShifted
    q11EdgeS000G030082F04AtanIndex_exact q11EdgeS000G030082F04AtanRatio_exact q11EdgeS000G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04AtanSeries.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6860191a12438427
  have hBridge5 : q11EdgeS000G030082F04AtanSeries.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d5c139a455259e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082F04AtanSeries.lo) = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082F04AtanSeries.hi) = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082F04AtanShifted.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b46235dba11438c
  have hBridge17 : q11EdgeS000G030082F04AtanShifted.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57ce6b6a5c00fc2a
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082F04AtanSeries.lo) = q11EdgeS000G030082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082F04AtanSeries.hi) = q11EdgeS000G030082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f35cafcc3de3b6fa : q11EdgeS000G030082F04AtanPositive.lo = N3.frac (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd13e9fea1d77c79 : q11EdgeS000G030082F04AtanPositive.hi = N3.frac (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F04AtanPositive_exact : atanP q11EdgeS000G030082F04AtanMagnitude = q11EdgeS000G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082F04AtanMagnitude q11EdgeS000G030082F04AtanReduced q11EdgeS000G030082F04AtanShifted q11EdgeS000G030082F04AtanPositive
    q11EdgeS000G030082F04AtanReduced_exact q11EdgeS000G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04AtanMagnitude = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (55270250099998933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54841608357998933548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082F04AtanShifted.lo = N3.frac (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b46235dba11438c
  have hBridge24 : q11EdgeS000G030082F04AtanShifted.hi = N3.frac (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57ce6b6a5c00fc2a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (29582602450597750177884375115896261849432731537295449930660501072410975640143923758577575316816204539785562604466100833711795675828428582355033 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F04AtanShifted.hi) = N3.frac (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (29582602447128447223115705307388052321591379638944203688324575389935801395958096755059635068973185014417804851756523309390440344620241645535143 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F04AtanShifted.lo) = N3.frac (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082F04AtanPositive.lo = N3.frac (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f35cafcc3de3b6fa
  have hBridge46 : q11EdgeS000G030082F04AtanPositive.hi = N3.frac (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd13e9fea1d77c79
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F04AtanShifted.hi) = q11EdgeS000G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F04AtanShifted.lo) = q11EdgeS000G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082F04AtanValue_exact : atanI q11EdgeS000G030082F04AtanArgument = q11EdgeS000G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082F04AtanArgument q11EdgeS000G030082F04AtanMagnitude q11EdgeS000G030082F04AtanPositive q11EdgeS000G030082F04AtanValue
    q11EdgeS000G030082F04AtanMagnitude_exact q11EdgeS000G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04AtanArgument = N3.frac (55270250099998933549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (55270250099998933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55270250099998933549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F04AtanPositive.lo = N3.frac (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f35cafcc3de3b6fa
  have hBridge10 : q11EdgeS000G030082F04AtanPositive.hi = N3.frac (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd13e9fea1d77c79
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718581867640 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69519644857341162387895563451924499976290416618405230194066080271453412556311148809037131924275909664605566243672680158500037757964188505096424389566621810688 rfl
  have hInt13 : (113721488026020538108195150643810996883384270804018307191067910795280981343539049044662758323108139722316845856725508314704271170422219212297034560550943228363 : Int) * 1099511627776 < ((1718581867640 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3236911444649087356091749717664753912509083586395307640111088666528580183839983315914592252171823248026762169114564252646775865060138560503575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G030082F04AtanPositive.lo) = N3.frac (1718581867640) 1099511627776 := root129_rdn_cert (1718581867640 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718581867642 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69519645257324565161321789182112004109740856432633787351808101116181437459856201102029177959243196191396296354507530533615928422544879200132273809290969481215 rfl
  have hInt17 : (113721488026086709811034837314185621928335312256843472970444157855373190328566140390976164156404289889879923831716740080851320968064924869030272023746631269941 : Int) * 1099511627776 ≤ (1718581867642 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3236911044665684582665523987477249779058643772166750482369067821800555280294931022922546217204536721236032058279713877530885200479447865467726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G030082F04AtanPositive.hi) = N3.frac (1718581867642) 1099511627776 := root129_rup_cert (1718581867642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082F04AtanValue.lo = N3.frac (214822733455) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G030082F04AtanValue.hi = N3.frac (859290933821) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718581867640 : Int) * 137438953472 = (214822733455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082F04AtanPositive.lo) = q11EdgeS000G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718581867642 : Int) * 549755813888 = (859290933821 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082F04AtanPositive.hi) = q11EdgeS000G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082F04 : EV := ⟨⟨((3584995781621 : Rat) / 549755813888), ((7169991563467 : Rat) / 1099511627776)⟩, ⟨((1062279981091 : Rat) / 549755813888), ((4249119924429 : Rat) / 2199023255552)⟩, ⟨((214822733455 : Rat) / 137438953472), ((859290933821 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G030082F04AtU_exact : edge q11EdgeS000G030082F04U q11EdgeS000G030082Y = q11EdgeS000G030082F04 := by
  refine q11Edge082_exact q11EdgeS000G030082F04U q11EdgeS000G030082Y q11EdgeS000G030082F04LogArgument q11EdgeS000G030082F04AtanArgument q11EdgeS000G030082F04LogValue q11EdgeS000G030082F04AtanValue q11EdgeS000G030082F04
    q11EdgeS000G030082F04LogArgument_exact q11EdgeS000G030082F04AtanArgument_exact q11EdgeS000G030082F04LogValue_exact q11EdgeS000G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F04U = N3.frac (55270250099998933549) (8004379534691005000) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (8004379534691005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004379534691004999 rfl
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (55270250099998933549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55270250099998933549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082F04LogValue.lo = N3.frac (1062279981091) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G030082F04LogValue.hi = N3.frac (4249119924429) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1062279981091 : Int) * (549755813888 : Int) = (1062279981091 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) = N3.frac (1062279981091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249119924429 : Int) * (2199023255552 : Int) = (4249119924429 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) = N3.frac (4249119924429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082F04AtanValue.lo = N3.frac (214822733455) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G030082F04AtanValue.hi = N3.frac (859290933821) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1062279981091 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512524167203 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (512524167203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55270250099998933549 : Int) * (512524167203 : Int) * (4400454185762504184367677440000 : Int) = (28327338903603480888389362193447 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (28327338903603480888389362193447) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1718927416313478197018624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (214822733455 : Int) * (1718927416313478197018624 : Int) = (143878110452113872828125 : Int) * 1600875906938201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.lo) = N3.frac (143878110452113872828125) (1718927416313478197018624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1718927416313478197018624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((28327338903603480888389362193447 : Int) * 1718927416313478197018624 + (143878110452113872828125 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (28695666866360892402829362193447 : Int) * 4400454185762504184367677440000 * 1718927416313478197018624 := rfl
  have hBridge57 : ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.lo)) = N3.frac (28695666866360892402829362193447) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249119924429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050096668877 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050096668877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55270250099998933549 : Int) * (2050096668877 : Int) * (17601816743050016737470709760000 : Int) = (113309355618006489810057379454473 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (113309355618006489810057379454473) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (859290933821 : Int) * (6875709665253912788074496 : Int) = (575512441809125244034375 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.hi) = N3.frac (575512441809125244034375) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((113309355618006489810057379454473 : Int) * 6875709665253912788074496 + (575512441809125244034375 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (114782667469037850434785379454473 : Int) * 17601816743050016737470709760000 * 6875709665253912788074496 := rfl
  have hBridge77 : ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.hi)) = N3.frac (114782667469037850434785379454473) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7169991563242 : Int) * 4400454185762504184367677440000 ≤ (28695666866360892402829362193447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194226679934185962368109903872 rfl
  have hInt80 : (28695666866360892402829362193447 : Int) * 1099511627776 < ((7169991563242 : Int)+1) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4206227505828318221999567536127 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.lo))) = N3.frac (7169991563242) 1099511627776 := root129_rdn_cert (7169991563242 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7169991563467 : Int)-1) * 17601816743050016737470709760000 < (114782667469037850434785379454473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9923515171819158710329486082047 rfl
  have hInt84 : (114782667469037850434785379454473 : Int) * 1099511627776 ≤ (7169991563467 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7678301571230858027141223677952 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.hi))) = N3.frac (7169991563467) 1099511627776 := root129_rup_cert (7169991563467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082F04.g.lo = N3.frac (3584995781621) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7169991563242 : Int) * 549755813888 = (3584995781621 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.lo))) = q11EdgeS000G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082F04.g.hi = N3.frac (7169991563467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7169991563467 : Int) * 1099511627776 = (7169991563467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F04AtanValue.hi))) = q11EdgeS000G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082F04.l.lo = N3.frac (1062279981091) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062279981091 : Int) * 549755813888 = (1062279981091 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.lo) = q11EdgeS000G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082F04.l.hi = N3.frac (4249119924429) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249119924429 : Int) * 2199023255552 = (4249119924429 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F04LogValue.hi) = q11EdgeS000G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082F04.a.lo = N3.frac (214822733455) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214822733455 : Int) * 137438953472 = (214822733455 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G030082F04AtanValue.lo = q11EdgeS000G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082F04.a.hi = N3.frac (859290933821) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859290933821 : Int) * 549755813888 = (859290933821 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G030082F04AtanValue.hi = q11EdgeS000G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082F04_exact : edge (q11EdgeS000G030082X + frequencyEdge 4) q11EdgeS000G030082Y = q11EdgeS000G030082F04 := by
  rw [q11EdgeS000G030082F04U_exact]
  exact q11EdgeS000G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
