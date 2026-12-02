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
def q11EdgeS000G030082F01U : Rat := ((31257111495925918549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082F01LogArgument : Rat := ((977190752811729008232620566669382265401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082F01AtanArgument : Rat := ((31257111495925918549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082F01U_exact : q11EdgeS000G030082X + frequencyEdge 1 = q11EdgeS000G030082F01U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 2 + (3 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (31257111495925918549 : Int) * 8004379534691005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G030082X + frequencyEdge 1) = N3.frac (31257111495925918549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082F01U = N3.frac (31257111495925918549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31257111495925918549 : Int) * 8004379534691005000 = (31257111495925918549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X + frequencyEdge 1) = q11EdgeS000G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082F01LogArgument_exact : q11EdgeS000G030082F01U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082F01LogArgument := by
  have hBridge1 : q11EdgeS000G030082F01U = N3.frac (31257111495925918549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31257111495925918549 : Int) * (31257111495925918549 : Int) * (64070091735380189716260827910025000000 : Int) = (977007019068744213668620566669382265401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082F01U * q11EdgeS000G030082F01U) = N3.frac (977007019068744213668620566669382265401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01U ^ 2) = (q11EdgeS000G030082F01U * q11EdgeS000G030082F01U) := pow_two q11EdgeS000G030082F01U
  have hBridge8 : (q11EdgeS000G030082F01U ^ 2) = N3.frac (977007019068744213668620566669382265401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((977007019068744213668620566669382265401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082F01U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082F01LogArgument = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 = (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082F01U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082F01AtanArgument_exact : q11EdgeS000G030082F01U / q11EdgeS000G030082Y = q11EdgeS000G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G030082F01U = N3.frac (31257111495925918549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31257111495925918549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (31257111495925918549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082F01U / q11EdgeS000G030082Y) = N3.frac (31257111495925918549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082F01AtanArgument = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31257111495925918549 : Int) * 428641742000000000 = (31257111495925918549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082F01U / q11EdgeS000G030082Y) = q11EdgeS000G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082F01LogK : Int := 4
def q11EdgeS000G030082F01LogDown : Rat := ((1048102716659 : Rat) / 1099511627776)
def q11EdgeS000G030082F01LogUp : Rat := ((262025679165 : Rat) / 274877906944)
def q11EdgeS000G030082F01LogY : Rat := ((-51408911117 : Rat) / 2147614344435)
theorem q11EdgeS000G030082F01LogK_exact : logRed q11EdgeS000G030082F01LogArgument = q11EdgeS000G030082F01LogK := by
  have hBridge1 : q11EdgeS000G030082F01LogArgument = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17764741734949649560413651257115894601 : Int) * 977190752811729008232620566669382265401 + (-270946097926300682641028667630216610885 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082F01LogArgument.num = (977190752811729008232620566669382265401 : Int) ∧ q11EdgeS000G030082F01LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (17764741734949649560413651257115894601) (-270946097926300682641028667630216610885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 977190752811729008232620566669382265401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (977190752811729008232620566669382265401 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 977190752811729008232620566669382265401 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1025121467766083035460173246560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (977190752811729008232620566669382265401 : Int) * 1 * (1025121467766083035460173246560400000000 : Int) = (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082F01LogArgument / pow2z (4 : Int)) = N3.frac (977190752811729008232620566669382265401) (1025121467766083035460173246560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1025121467766083035460173246560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025121467766083035460173246560399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (977190752811729008232620566669382265401 : Int) * 3 ≤ (4 : Int) * 1025121467766083035460173246560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168913612629145117142831286233453203797 rfl
  have hBridge42 : (q11EdgeS000G030082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1025121467766083035460173246560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025121467766083035460173246560399999999 rfl
  have hInt45 : (2 : Int) * 1025121467766083035460173246560400000000 ≤ (977190752811729008232620566669382265401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881329322903020953777515206887346796203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 125 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 977190752811729008232620566669382265401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G030082F01LogDown_exact : rdn (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK) = q11EdgeS000G030082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogArgument = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025121467766083035460173246560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (977190752811729008232620566669382265401 : Int) * 1 * (1025121467766083035460173246560400000000 : Int) = (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK) = N3.frac (977190752811729008232620566669382265401) (1025121467766083035460173246560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1025121467766083035460173246560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048102716659 : Int) * 1025121467766083035460173246560400000000 ≤ (977190752811729008232620566669382265401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585881301666134202080957921736355378176 rfl
  have hInt18 : (977190752811729008232620566669382265401 : Int) * 1099511627776 < ((1048102716659 : Int)+1) * 1025121467766083035460173246560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439240166099948833379215324824044621823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK)) = N3.frac (1048102716659) 1099511627776 := root129_rdn_cert (1048102716659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F01LogDown = N3.frac (1048102716659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048102716659 : Int) * 1099511627776 = (1048102716659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK)) = q11EdgeS000G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F01LogUp_exact : rup (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK) = q11EdgeS000G030082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogArgument = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025121467766083035460173246560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (977190752811729008232620566669382265401 : Int) * 1 * (1025121467766083035460173246560400000000 : Int) = (977190752811729008232620566669382265401 : Int) * 64070091735380189716260827910025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK) = N3.frac (977190752811729008232620566669382265401) (1025121467766083035460173246560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1025121467766083035460173246560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048102716660 : Int)-1) * 1025121467766083035460173246560400000000 < (977190752811729008232620566669382265401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585881301666134202080957921736355378175 rfl
  have hInt18 : (977190752811729008232620566669382265401 : Int) * 1099511627776 ≤ (1048102716660 : Int) * 1025121467766083035460173246560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439240166099948833379215324824044621824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK)) = N3.frac (1048102716660) 1099511627776 := root129_rup_cert (1048102716660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F01LogUp = N3.frac (262025679165) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048102716660 : Int) * 274877906944 = (262025679165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082F01LogArgument / pow2z q11EdgeS000G030082F01LogK)) = q11EdgeS000G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F01LogY_exact : logCoordinate q11EdgeS000G030082F01LogDown = q11EdgeS000G030082F01LogY := by
  have hBridge1 : q11EdgeS000G030082F01LogDown = N3.frac (1048102716659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048102716659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51408911117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082F01LogDown - (1 : Rat)) = N3.frac (-51408911117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048102716659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147614344435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082F01LogDown + (1 : Rat)) = N3.frac (2147614344435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51408911117 : Int) * 1099511627776 * (2147614344435 : Int) = (-51408911117 : Int) * 1099511627776 * (2147614344435 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082F01LogDown - (1 : Rat)) / (q11EdgeS000G030082F01LogDown + (1 : Rat))) = N3.frac (-51408911117) (2147614344435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082F01LogDown = ((q11EdgeS000G030082F01LogDown - (1 : Rat)) / (q11EdgeS000G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082F01LogDown = N3.frac (-51408911117) (2147614344435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt23 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51408911117 : Int) * 2147614344435 = (-51408911117 : Int) * 2147614344435 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082F01LogDown = q11EdgeS000G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082F01LogH0 : Rat := ((7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908 : Rat) / 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625)
def q11EdgeS000G030082F01LogH1 : Rat := ((553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147 : Rat) / 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625)
def q11EdgeS000G030082F01LogH2 : Rat := ((71980854801407899941325273323330445008259750700958102530456134346567946848 : Rat) / 359756961713251310526885997139782940308171689557616249300274240950816140625)
def q11EdgeS000G030082F01LogH3 : Rat := ((11147877226178133585039204356430444254011662924107 : Rat) / 78000361356216329603170193202840291447975381035625)
def q11EdgeS000G030082F01LogH4 : Rat := ((1879944703034549756512988 : Rat) / 16911573698884240990053825)
def q11EdgeS000G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F01LogP1 : Rat := ((2642876142235606187689 : Rat) / 4612247372422974815469225)
def q11EdgeS000G030082F01LogP2 : Rat := ((6984794303198160108757174707353344295160721 : Rat) / 21272825824422635346319143600774624940356922100625)
def q11EdgeS000G030082F01LogP3 : Rat := ((18459946222345592407298825988933301158218131270865856246346563769 : Rat) / 98115535012704902870968908310849892811319551697531704354620247532040765625)
def q11EdgeS000G030082F01LogP4 : Rat := ((48787351457989471006497216041297318189813636757181013276877469073090120721899221239841 : Rat) / 452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625)
def q11EdgeS000G030082F01LogP5 : Rat := ((128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449 : Rat) / 2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625)
def q11EdgeS000G030082F01LogP6 : Rat := ((340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361 : Rat) / 9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625)
theorem q11EdgeS000G030082F01LogH6_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 6 0 = q11EdgeS000G030082F01LogH6 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082F01LogH5_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 5 1 = q11EdgeS000G030082F01LogH5 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612247372422974815469225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH6)) = q11EdgeS000G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 5 0 q11EdgeS000G030082F01LogH6 q11EdgeS000G030082F01LogH5 q11EdgeS000G030082F01LogH6_exact hBridge32
theorem q11EdgeS000G030082F01LogH4_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 4 2 = q11EdgeS000G030082F01LogH4 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH4 = N3.frac (1879944703034549756512988) (16911573698884240990053825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50734721096652722970161475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (1 : Int) * (50734721096652722970161475 : Int) = (2642876142235606187689 : Int) * 4612247372422974815469225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH5) = N3.frac (2642876142235606187689) (50734721096652722970161475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50734721096652722970161475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16911573698884240990053825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50734721096652722970161475 + (2642876142235606187689 : Int) * 9) * (16911573698884240990053825 : Int) = (1879944703034549756512988 : Int) * 9 * 50734721096652722970161475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH5)) = N3.frac (1879944703034549756512988) (16911573698884240990053825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16911573698884240990053825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16911573698884240990053825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1879944703034549756512988 : Int) * 16911573698884240990053825 = (1879944703034549756512988 : Int) * 16911573698884240990053825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH5)) = q11EdgeS000G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 4 1 q11EdgeS000G030082F01LogH5 q11EdgeS000G030082F01LogH4 q11EdgeS000G030082F01LogH5_exact hBridge32
theorem q11EdgeS000G030082F01LogH3_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 3 3 = q11EdgeS000G030082F01LogH3 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH3 = N3.frac (11147877226178133585039204356430444254011662924107) (78000361356216329603170193202840291447975381035625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH4 = N3.frac (1879944703034549756512988) (16911573698884240990053825) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16911573698884240990053825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (1879944703034549756512988 : Int) * (78000361356216329603170193202840291447975381035625 : Int) = (4968461004372213157748184596116904300894204732 : Int) * 4612247372422974815469225 * 16911573698884240990053825 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH4) = N3.frac (4968461004372213157748184596116904300894204732) (78000361356216329603170193202840291447975381035625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78000361356216329603170193202840291447975381035625 + (4968461004372213157748184596116904300894204732 : Int) * 7) * (78000361356216329603170193202840291447975381035625 : Int) = (11147877226178133585039204356430444254011662924107 : Int) * 7 * 78000361356216329603170193202840291447975381035625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH4)) = N3.frac (11147877226178133585039204356430444254011662924107) (78000361356216329603170193202840291447975381035625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11147877226178133585039204356430444254011662924107 : Int) * 78000361356216329603170193202840291447975381035625 = (11147877226178133585039204356430444254011662924107 : Int) * 78000361356216329603170193202840291447975381035625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH4)) = q11EdgeS000G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 3 2 q11EdgeS000G030082F01LogH4 q11EdgeS000G030082F01LogH3 q11EdgeS000G030082F01LogH4_exact hBridge32
theorem q11EdgeS000G030082F01LogH2_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 2 4 = q11EdgeS000G030082F01LogH2 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH2 = N3.frac (71980854801407899941325273323330445008259750700958102530456134346567946848) (359756961713251310526885997139782940308171689557616249300274240950816140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH3 = N3.frac (11147877226178133585039204356430444254011662924107) (78000361356216329603170193202840291447975381035625) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78000361356216329603170193202840291447975381035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (11147877226178133585039204356430444254011662924107 : Int) * (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) = (29462458757637835948073895373856946625412789434852670401286156404718723 : Int) * 4612247372422974815469225 * 78000361356216329603170193202840291447975381035625 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH3) = N3.frac (29462458757637835948073895373856946625412789434852670401286156404718723) (359756961713251310526885997139782940308171689557616249300274240950816140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 359756961713251310526885997139782940308171689557616249300274240950816140625 + (29462458757637835948073895373856946625412789434852670401286156404718723 : Int) * 5) * (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) = (71980854801407899941325273323330445008259750700958102530456134346567946848 : Int) * 5 * 359756961713251310526885997139782940308171689557616249300274240950816140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH3)) = N3.frac (71980854801407899941325273323330445008259750700958102530456134346567946848) (359756961713251310526885997139782940308171689557616249300274240950816140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71980854801407899941325273323330445008259750700958102530456134346567946848 : Int) * 359756961713251310526885997139782940308171689557616249300274240950816140625 = (71980854801407899941325273323330445008259750700958102530456134346567946848 : Int) * 359756961713251310526885997139782940308171689557616249300274240950816140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH3)) = q11EdgeS000G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 2 3 q11EdgeS000G030082F01LogH3 q11EdgeS000G030082F01LogH2 q11EdgeS000G030082F01LogH3_exact hBridge32
theorem q11EdgeS000G030082F01LogH1_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 1 5 = q11EdgeS000G030082F01LogH1 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH1 = N3.frac (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147) (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH2 = N3.frac (71980854801407899941325273323330445008259750700958102530456134346567946848) (359756961713251310526885997139782940308171689557616249300274240950816140625) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359756961713251310526885997139782940308171689557616249300274240950816140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (71980854801407899941325273323330445008259750700958102530456134346567946848 : Int) * (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) = (190236483852366221551606931222882299528588505675613885698246629859007140134142187474061263954272 : Int) * 4612247372422974815469225 * 359756961713251310526885997139782940308171689557616249300274240950816140625 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH2) = N3.frac (190236483852366221551606931222882299528588505675613885698246629859007140134142187474061263954272) (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 + (190236483852366221551606931222882299528588505675613885698246629859007140134142187474061263954272 : Int) * 3) * (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) = (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147 : Int) * 3 * 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH2)) = N3.frac (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147) (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147 : Int) * 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 = (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147 : Int) * 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH2)) = q11EdgeS000G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 1 4 q11EdgeS000G030082F01LogH2 q11EdgeS000G030082F01LogH1 q11EdgeS000G030082F01LogH2_exact hBridge32
theorem q11EdgeS000G030082F01LogH0_exact : hsum (q11EdgeS000G030082F01LogY ^ 2) 0 6 = q11EdgeS000G030082F01LogH0 := by
  have hBridge1 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt2 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge6 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge8 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F01LogH0 = N3.frac (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908) (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F01LogH1 = N3.frac (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147) (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625) := rfl
  have hInt19 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2642876142235606187689 : Int) * (553286270274791069237424070974583177777883937042953947873917824171907802788866391984147415583876147 : Int) * (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) = (1462267083535766769762367416979254098712638133787931194864889509070251844003945061385600499646946549897883881012212154283 : Int) * 4612247372422974815469225 * 1659288101372816109047617392130080886435066045611835001964658732626146386946196749390020062959765625 := rfl
  have hBridge23 : ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH1) = N3.frac (1462267083535766769762367416979254098712638133787931194864889509070251844003945061385600499646946549897883881012212154283) (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 + (1462267083535766769762367416979254098712638133787931194864889509070251844003945061385600499646946549897883881012212154283 : Int) * 1) * (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) = (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908 : Int) * 1 * 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH1)) = N3.frac (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908) (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908 : Int) * 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 = (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908 : Int) * 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F01LogY ^ 2) * q11EdgeS000G030082F01LogH1)) = q11EdgeS000G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 0 5 q11EdgeS000G030082F01LogH1 q11EdgeS000G030082F01LogH0 q11EdgeS000G030082F01LogH1_exact hBridge32
theorem q11EdgeS000G030082F01LogP0_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F01LogP0 := by
  have hBridge1 : q11EdgeS000G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082F01LogP1_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F01LogP1 := by
  have hBridge1 : q11EdgeS000G030082F01LogP1 = N3.frac (2642876142235606187689) (4612247372422974815469225) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2642876142235606187689 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 1 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP0 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2642876142235606187689 : Int) * 4612247372422974815469225 = (2642876142235606187689 : Int) * 4612247372422974815469225 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP0 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 0 q11EdgeS000G030082F01LogP0 q11EdgeS000G030082F01LogP1 q11EdgeS000G030082F01LogP0_exact hBridge19
theorem q11EdgeS000G030082F01LogP2_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F01LogP2 := by
  have hBridge1 : q11EdgeS000G030082F01LogP2 = N3.frac (6984794303198160108757174707353344295160721) (21272825824422635346319143600774624940356922100625) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP1 = N3.frac (2642876142235606187689) (4612247372422974815469225) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21272825824422635346319143600774624940356922100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2642876142235606187689 : Int) * (2642876142235606187689 : Int) * (21272825824422635346319143600774624940356922100625 : Int) = (6984794303198160108757174707353344295160721 : Int) * 4612247372422974815469225 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP1 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (6984794303198160108757174707353344295160721) (21272825824422635346319143600774624940356922100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21272825824422635346319143600774624940356922100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21272825824422635346319143600774624940356922100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6984794303198160108757174707353344295160721 : Int) * 21272825824422635346319143600774624940356922100625 = (6984794303198160108757174707353344295160721 : Int) * 21272825824422635346319143600774624940356922100625 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP1 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 1 q11EdgeS000G030082F01LogP1 q11EdgeS000G030082F01LogP2 q11EdgeS000G030082F01LogP1_exact hBridge19
theorem q11EdgeS000G030082F01LogP3_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F01LogP3 := by
  have hBridge1 : q11EdgeS000G030082F01LogP3 = N3.frac (18459946222345592407298825988933301158218131270865856246346563769) (98115535012704902870968908310849892811319551697531704354620247532040765625) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP2 = N3.frac (6984794303198160108757174707353344295160721) (21272825824422635346319143600774624940356922100625) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (21272825824422635346319143600774624940356922100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98115535012704902870968908310849892811319551697531704354620247532040765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6984794303198160108757174707353344295160721 : Int) * (2642876142235606187689 : Int) * (98115535012704902870968908310849892811319551697531704354620247532040765625 : Int) = (18459946222345592407298825988933301158218131270865856246346563769 : Int) * 21272825824422635346319143600774624940356922100625 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP2 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (18459946222345592407298825988933301158218131270865856246346563769) (98115535012704902870968908310849892811319551697531704354620247532040765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98115535012704902870968908310849892811319551697531704354620247532040765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98115535012704902870968908310849892811319551697531704354620247532040765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18459946222345592407298825988933301158218131270865856246346563769 : Int) * 98115535012704902870968908310849892811319551697531704354620247532040765625 = (18459946222345592407298825988933301158218131270865856246346563769 : Int) * 98115535012704902870968908310849892811319551697531704354620247532040765625 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP2 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 2 q11EdgeS000G030082F01LogP2 q11EdgeS000G030082F01LogP3 q11EdgeS000G030082F01LogP2_exact hBridge19
theorem q11EdgeS000G030082F01LogP4_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F01LogP4 := by
  have hBridge1 : q11EdgeS000G030082F01LogP4 = N3.frac (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841) (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP3 = N3.frac (18459946222345592407298825988933301158218131270865856246346563769) (98115535012704902870968908310849892811319551697531704354620247532040765625) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (98115535012704902870968908310849892811319551697531704354620247532040765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18459946222345592407298825988933301158218131270865856246346563769 : Int) * (2642876142235606187689 : Int) * (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 : Int) = (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841 : Int) * 98115535012704902870968908310849892811319551697531704354620247532040765625 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP3 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841) (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841 : Int) * 452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 = (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841 : Int) * 452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP3 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 3 q11EdgeS000G030082F01LogP3 q11EdgeS000G030082F01LogP4 q11EdgeS000G030082F01LogP3_exact hBridge19
theorem q11EdgeS000G030082F01LogP5_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F01LogP5 := by
  have hBridge1 : q11EdgeS000G030082F01LogP5 = N3.frac (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449) (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP4 = N3.frac (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841) (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48787351457989471006497216041297318189813636757181013276877469073090120721899221239841 : Int) * (2642876142235606187689 : Int) * (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 : Int) = (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449 : Int) * 452533118556222575194804743308203878118654376075955000535816017988949014621690022560914562625390625 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP4 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449) (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449 : Int) * 2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 = (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449 : Int) * 2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP4 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 4 q11EdgeS000G030082F01LogP4 q11EdgeS000G030082F01LogP5 q11EdgeS000G030082F01LogP4_exact hBridge19
theorem q11EdgeS000G030082F01LogP6_exact : (q11EdgeS000G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F01LogP6 := by
  have hBridge1 : q11EdgeS000G030082F01LogP6 = N3.frac (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361) (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625) := rfl
  have hBridge2 : q11EdgeS000G030082F01LogP5 = N3.frac (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449) (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625) := rfl
  have hBridge3 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hInt4 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge8 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge10 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge9.trans hBridge8
  have hInt11 : (2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128938927211183890094732494369506975793522965536289532594588762403271928174097032585170894865398913930517449 : Int) * (2642876142235606187689 : Int) * (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 : Int) = (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361 : Int) * 2087194686995312119004341728772787586000664229240935471091469112759236483940210033300105135051398494823113149560008291015625 * 4612247372422974815469225 := rfl
  have hBridge15 : (q11EdgeS000G030082F01LogP5 * (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361) (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361 : Int) * 9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 = (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361 : Int) * 9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 := rfl
  have hBridge19 : (q11EdgeS000G030082F01LogP5 * (q11EdgeS000G030082F01LogY ^ 2)) = q11EdgeS000G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01LogY ^ 2) 5 q11EdgeS000G030082F01LogP5 q11EdgeS000G030082F01LogP6 q11EdgeS000G030082F01LogP5_exact hBridge19
def q11EdgeS000G030082F01LogPositive : QI := ⟨((1497921979993 : Rat) / 549755813888), ((748960989997 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082F01LogPositive_exact : logPos q11EdgeS000G030082F01LogArgument q11EdgeS000G030082F01LogK = q11EdgeS000G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082F01LogArgument q11EdgeS000G030082F01LogK q11EdgeS000G030082F01LogDown q11EdgeS000G030082F01LogUp q11EdgeS000G030082F01LogY q11EdgeS000G030082F01LogH0 q11EdgeS000G030082F01LogP6 q11EdgeS000G030082F01LogPositive
    q11EdgeS000G030082F01LogDown_exact q11EdgeS000G030082F01LogUp_exact q11EdgeS000G030082F01LogY_exact q11EdgeS000G030082F01LogH0_exact q11EdgeS000G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01LogDown = N3.frac (1048102716659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082F01LogUp = N3.frac (262025679165) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G030082F01LogY = N3.frac (-51408911117) (2147614344435) := rfl
  have hBridge7 : q11EdgeS000G030082F01LogH0 = N3.frac (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908) (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625) := rfl
  have hBridge8 : q11EdgeS000G030082F01LogP6 = N3.frac (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361) (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048102716659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048102716658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147614344435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147614344434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51408911117 : Int) * 1 < (0 : Int) * 2147614344435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51408911116 rfl
  have hBridge16 : q11EdgeS000G030082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082F01LogY) = N3.frac (51408911117) (2147614344435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51408911117) (2147614344435))
  have hInt18 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51408911117 : Int) * (7654509452733013536452348706250533736101148145350551325196918302959604026291440733828437762354774760901312765601042612544908 : Int) * (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) = (-393509996099787805627036634145523631173033859125975889883994935559160761429132007823259412051862984303730514775401454750850644542942236 : Int) * 2147614344435 * 7653047185649477769682586338833554482002435507216763394002053413450533774447436788767052161855127814351414881720030400390625 := rfl
  have hBridge22 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0) = N3.frac (-393509996099787805627036634145523631173033859125975889883994935559160761429132007823259412051862984303730514775401454750850644542942236) (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-393509996099787805627036634145523631173033859125975889883994935559160761429132007823259412051862984303730514775401454750850644542942236 : Int) * (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) = (-787019992199575611254073268291047262346067718251951779767989871118321522858264015646518824103725968607461029550802909501701289085884472 : Int) * 1 * 16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) = N3.frac (-787019992199575611254073268291047262346067718251951779767989871118321522858264015646518824103725968607461029550802909501701289085884472) (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20674349262550023707729622916326972024587644345031151670629255578647950104291969231328678838553111450372635450834848823916248333874486173704650910619442138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51408911117 : Int) * (340769614531891307791055130190872010685942560002151392427244908614040724810214182429435973559912813673473274584172008793983485361 : Int) * (20674349262550023707729622916326972024587644345031151670629255578647950104291969231328678838553111450372635450834848823916248333874486173704650910619442138671875 : Int) = (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 2147614344435 * 9626658210829321684777715371530721084610049835477248978644674331220390084250200716986755945537618654526816354750368397427614723080595036836181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) = N3.frac (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237) (20674349262550023707729622916326972024587644345031151670629255578647950104291969231328678838553111450372635450834848823916248333874486173704650910619442138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147614344435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51408911117 : Int) * (-51408911117 : Int) * (4612247372422974815469225 : Int) = (2642876142235606187689 : Int) * 2147614344435 * 2147614344435 := rfl
  have hBridge37 : (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) = N3.frac (2642876142235606187689) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082F01LogY ^ 2) = (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogY) := pow_two q11EdgeS000G030082F01LogY
  have hBridge39 : (q11EdgeS000G030082F01LogY ^ 2) = N3.frac (2642876142235606187689) (4612247372422974815469225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612247372422974815469225 - (2642876142235606187689 : Int) * 1) * (4612247372422974815469225 : Int) = (4609604496280739209281536 : Int) * 1 * 4612247372422974815469225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2)) = N3.frac (4609604496280739209281536) (4612247372422974815469225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20674349262550023707729622916326972024587644345031151670629255578647950104291969231328678838553111450372635450834848823916248333874486173704650910619442138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612247372422974815469225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20662502598654904919231903652802912778853869352313692027079644406636233807259347331498855988242782461523051977417544763103779714614062749783353301401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609604496280739209281536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 4612247372422974815469225 * (20662502598654904919231903652802912778853869352313692027079644406636233807259347331498855988242782461523051977417544763103779714614062749783353301401600000000000 : Int) = (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 20674349262550023707729622916326972024587644345031151670629255578647950104291969231328678838553111450372635450834848823916248333874486173704650910619442138671875 * (4609604496280739209281536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))) = N3.frac (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237) (20662502598654904919231903652802912778853869352313692027079644406636233807259347331498855988242782461523051977417544763103779714614062749783353301401600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20662502598654904919231903652802912778853869352313692027079644406636233807259347331498855988242782461523051977417544763103779714614062749783353301401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * (10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 : Int) = (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 1 * 20662502598654904919231903652802912778853869352313692027079644406636233807259347331498855988242782461523051977417544763103779714614062749783353301401600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2)))) = N3.frac (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237) (10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G030082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G030082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262025679165 : Int) * 1099511627776 - (1048102716659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048102716659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048102716659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048102716659 : Int) = (1 : Int) * 1099511627776 * (1048102716659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) / q11EdgeS000G030082F01LogDown) = N3.frac (1) (1048102716659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-787019992199575611254073268291047262346067718251951779767989871118321522858264015646518824103725968607461029550802909501701289085884472 : Int) * 10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 - (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875) * (22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000 : Int) = (-1088355268411798811206819055691923207084205161305053786070992211572779073360819315882269939654678406147081645697600819991663202943292747932136914356860808860819 : Int) * 16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 * 10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) = N3.frac (-1088355268411798811206819055691923207084205161305053786070992211572779073360819315882269939654678406147081645697600819991663202943292747932136914356860808860819) (22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1088355268411798811206819055691923207084205161305053786070992211572779073360819315882269939654678406147081645697600819991663202943292747932136914356860808860819 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000) * (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Int) = (3023883231332863261904710005986462333760478454977436983175145908632692388497736045654612448680146133645927485062116205822015103578391937899968295680780814355011202921241 : Int) * 22728752858520395411155094018083204056739256287545061229787608847299857187985282064648741587067060707675357175159299239414157686075469024761688631541760000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogK : Rat) * L2.lo)) = N3.frac (3023883231332863261904710005986462333760478454977436983175145908632692388497736045654612448680146133645927485062116205822015103578391937899968295680780814355011202921241) (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-787019992199575611254073268291047262346067718251951779767989871118321522858264015646518824103725968607461029550802909501701289085884472 : Int) * 10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 + (17518594824844351804135242795629402442076695268518040262070020396130007279986557598247697089183919912408969833772633935129239363289519658237 : Int) * 16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875) * (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) = (-5441776342058994055648686192313040295730050465021422076629273761956498481038556130696489538113687763573958892525957861885318678373465793087841305791934611822881 : Int) * 16435793914538724940036973578109310891446516537904696027852225552571422103310758113474054300509949834461448255919866153543182677294921875 * 10331251299327452459615951826401456389426934676156846013539822203318116903629673665749427994121391230761525988708772381551889857307031374891676650700800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) = N3.frac (-5441776342058994055648686192313040295730050465021422076629273761956498481038556130696489538113687763573958892525957861885318678373465793087841305791934611822881) (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048102716659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5441776342058994055648686192313040295730050465021422076629273761956498481038556130696489538113687763573958892525957861885318678373465793087841305791934611822881 : Int) * 1048102716659 + (1 : Int) * 113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000) * (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) = (-5441776341950565976524094101366994810855100436029126046426254783952868789335603498420627154360977025400183444469721009612209588797275916675319714188734611822881 : Int) * 113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 * 1048102716659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) / q11EdgeS000G030082F01LogDown)) = N3.frac (-5441776341950565976524094101366994810855100436029126046426254783952868789335603498420627154360977025400183444469721009612209588797275916675319714188734611822881) (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5441776341950565976524094101366994810855100436029126046426254783952868789335603498420627154360977025400183444469721009612209588797275916675319714188734611822881 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000) * (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Int) = (3023883231333922129873114070774187227635371299224095254318344066832515902189769690751650726880069186835655996934768786920644142342282307116507827041299162137984325700839 : Int) * 113643764292601977055775470090416020283696281437725306148938044236499285939926410323243707935335303538376785875796496197070788430377345123808443157708800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) / q11EdgeS000G030082F01LogDown)) + ((q11EdgeS000G030082F01LogK : Rat) * L2.hi)) = N3.frac (3023883231333922129873114070774187227635371299224095254318344066832515902189769690751650726880069186835655996934768786920644142342282307116507827041299162137984325700839) (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995843959986 : Int) * 1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 ≤ (3023883231332863261904710005986462333760478454977436983175145908632692388497736045654612448680146133645927485062116205822015103578391937899968295680780814355011202921241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 640373943334784263111532195788222396155147989024449576609151294525487043749368700427933293329321005232695410801773254699639310675584057649338117235266649538235990016 rfl
  have hInt115 : (3023883231332863261904710005986462333760478454977436983175145908632692388497736045654612448680146133645927485062116205822015103578391937899968295680780814355011202921241 : Int) * 1099511627776 < ((2995843959986 : Int)+1) * 1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109162011726606397922195792905930725686816350426261743284113936952537852213344482112498902012679502611728104157523384919819778954728176917042489594764733350461764009983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogK : Rat) * L2.lo))) = N3.frac (2995843959986) 1099511627776 := root129_rdn_cert (2995843959986 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995843959988 : Int)-1) * 1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 < (3023883231333922129873114070774187227635371299224095254318344066832515902189769690751650726880069186835655996934768786920644142342282307116507827041299162137984325700839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55075631813213013724166175154352549530855802645513569528999478495198832189894258065232468573545550006653358523941428347483008732293771138685980376094270903240898904063 rfl
  have hInt119 : (3023883231333922129873114070774187227635371299224095254318344066832515902189769690751650726880069186835655996934768786920644142342282307116507827041299162137984325700839 : Int) * 1099511627776 ≤ (2995843959988 : Int) * 1109802385669941182185307325101718948082971498415286192860723088247063339257093850812926835306008823616960799568325158174519418265403760974691827712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1054726753856728168461141149947366398552115695769772623331723609751864507067199592747694366732463273610307441044383729827036409533109989836005847335905729096759101095936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) / q11EdgeS000G030082F01LogDown)) + ((q11EdgeS000G030082F01LogK : Rat) * L2.hi))) = N3.frac (2995843959988) 1099511627776 := root129_rup_cert (2995843959988 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082F01LogPositive.lo = N3.frac (1497921979993) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G030082F01LogPositive.hi = N3.frac (748960989997) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995843959986 : Int) * 549755813888 = (1497921979993 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogK : Rat) * L2.lo))) = q11EdgeS000G030082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995843959988 : Int) * 274877906944 = (748960989997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082F01LogY * q11EdgeS000G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F01LogY) * q11EdgeS000G030082F01LogP6) / ((1 : Rat) - (q11EdgeS000G030082F01LogY ^ 2))))) + ((q11EdgeS000G030082F01LogUp - q11EdgeS000G030082F01LogDown) / q11EdgeS000G030082F01LogDown)) + ((q11EdgeS000G030082F01LogK : Rat) * L2.hi))) = q11EdgeS000G030082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082F01LogValue : QI := ⟨((1497921979993 : Rat) / 549755813888), ((748960989997 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082F01LogValue_exact : logI q11EdgeS000G030082F01LogArgument = q11EdgeS000G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082F01LogArgument q11EdgeS000G030082F01LogK q11EdgeS000G030082F01LogPositive q11EdgeS000G030082F01LogValue q11EdgeS000G030082F01LogK_exact q11EdgeS000G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01LogArgument = N3.frac (977190752811729008232620566669382265401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (977190752811729008232620566669382265401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977190752811729008232620566669382265400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F01LogPositive.lo = N3.frac (1497921979993) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G030082F01LogPositive.hi = N3.frac (748960989997) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G030082F01LogValue.lo = N3.frac (1497921979993) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G030082F01LogValue.hi = N3.frac (748960989997) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497921979993 : Int) * 549755813888 = (1497921979993 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G030082F01LogPositive.lo = q11EdgeS000G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748960989997 : Int) * 274877906944 = (748960989997 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G030082F01LogPositive.hi = q11EdgeS000G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082F01AtanMagnitude : Rat := ((31257111495925918549 : Rat) / 428641742000000000)
def q11EdgeS000G030082F01AtanReduced : Rat := ((428641742000000000 : Rat) / 31257111495925918549)
def q11EdgeS000G030082F01AtanRatio : Rat := ((428641742000000000 : Rat) / 31257111495925918549)
def q11EdgeS000G030082F01AtanDown : Rat := ((15078059261 : Rat) / 1099511627776)
def q11EdgeS000G030082F01AtanUp : Rat := ((7539029631 : Rat) / 549755813888)
def q11EdgeS000G030082F01AtanIndex : Nat := 0
theorem q11EdgeS000G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082F01AtanArgument = q11EdgeS000G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082F01AtanArgument = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (31257111495925918549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31257111495925918549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082F01AtanMagnitude = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31257111495925918549 : Int) * 428641742000000000 = (31257111495925918549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082F01AtanArgument = q11EdgeS000G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082F01AtanMagnitude = q11EdgeS000G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G030082F01AtanMagnitude = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (31257111495925918549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30828469753925918548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (31257111495925918549 : Int) = (428641742000000000 : Int) * 1 * (31257111495925918549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082F01AtanMagnitude) = N3.frac (428641742000000000) (31257111495925918549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082F01AtanReduced = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hInt14 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 31257111495925918549 = (428641742000000000 : Int) * 31257111495925918549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082F01AtanMagnitude) = q11EdgeS000G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082F01AtanIndex_exact : atIdx q11EdgeS000G030082F01AtanReduced = q11EdgeS000G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G030082F01AtanReduced = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31257111495925918549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31257111495925918548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 31257111495925918549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27827977559925918548 rfl
  have hBridge13 : q11EdgeS000G030082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082F01AtanIndex]
theorem q11EdgeS000G030082F01AtanRatio_exact : (q11EdgeS000G030082F01AtanReduced - (q11EdgeS000G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082F01AtanReduced * ((q11EdgeS000G030082F01AtanIndex : Rat) / 4)) = q11EdgeS000G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G030082F01AtanReduced = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 31257111495925918549) * (31257111495925918549 : Int) = (428641742000000000 : Int) * 31257111495925918549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082F01AtanReduced - ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (31257111495925918549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31257111495925918549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082F01AtanReduced * ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082F01AtanReduced * ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (31257111495925918549 : Int) = (428641742000000000 : Int) * 31257111495925918549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F01AtanReduced - ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F01AtanReduced * ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (31257111495925918549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082F01AtanRatio = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hInt35 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31257111495925918549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 31257111495925918549 = (428641742000000000 : Int) * 31257111495925918549 := rfl
  have hBridge38 : ((q11EdgeS000G030082F01AtanReduced - ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F01AtanReduced * ((q11EdgeS000G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082F01AtanDown_exact : rdn q11EdgeS000G030082F01AtanRatio = q11EdgeS000G030082F01AtanDown := by
  have hBridge1 : q11EdgeS000G030082F01AtanRatio = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hInt2 : 0 < (31257111495925918549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15078059261 : Int) * 31257111495925918549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15904865844318867711 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((15078059261 : Int)+1) * 31257111495925918549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15352245651607050837 rfl
  have hBridge5 : (rdn q11EdgeS000G030082F01AtanRatio) = N3.frac (15078059261) 1099511627776 := root129_rdn_cert (15078059261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15078059261 : Int) * 1099511627776 = (15078059261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082F01AtanRatio) = q11EdgeS000G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082F01AtanUp_exact : rup q11EdgeS000G030082F01AtanRatio = q11EdgeS000G030082F01AtanUp := by
  have hBridge1 : q11EdgeS000G030082F01AtanRatio = N3.frac (428641742000000000) (31257111495925918549) := rfl
  have hInt2 : 0 < (31257111495925918549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15078059262 : Int)-1) * 31257111495925918549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15904865844318867710 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (15078059262 : Int) * 31257111495925918549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15352245651607050838 rfl
  have hBridge5 : (rup q11EdgeS000G030082F01AtanRatio) = N3.frac (15078059262) 1099511627776 := root129_rup_cert (15078059262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F01AtanUp = N3.frac (7539029631) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15078059262 : Int) * 549755813888 = (7539029631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082F01AtanRatio) = q11EdgeS000G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082F01AtanH0 : Rat := ((8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G030082F01AtanH1 : Rat := ((2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G030082F01AtanH2 : Rat := ((1224260566648274315371391224608350939570409040566827749621009837453584829693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G030082F01AtanH3 : Rat := ((144667502155267493031095667918256103694094326239215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G030082F01AtanH4 : Rat := ((13296137884921216870972847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F01AtanP1 : Rat := ((227347871078227866121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082F01AtanP2 : Rat := ((51687054483802518637084355819845099586641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082F01AtanP3 : Rat := ((11750941799196874574926686133992685313664181036732664588089561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082F01AtanP4 : Rat := ((2671551601211570046326848043217451321914685621570348536353883519339298789065662881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082F01AtanP5 : Rat := ((607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082F01AtanP6 : Rat := ((138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082F01AtanH6_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 6 0 = q11EdgeS000G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082F01AtanH5_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 5 1 = q11EdgeS000G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-227347871078227866121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH6)) = q11EdgeS000G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 5 0 q11EdgeS000G030082F01AtanH6 q11EdgeS000G030082F01AtanH5 q11EdgeS000G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6ee1ccc3e668474c : q11EdgeS000G030082F01AtanH4 = N3.frac (13296137884921216870972847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanH4_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 4 2 = q11EdgeS000G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH4 = N3.frac (13296137884921216870972847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ee1ccc3e668474c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227347871078227866121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-227347871078227866121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH5) = N3.frac (-227347871078227866121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-227347871078227866121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296137884921216870972847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH5)) = N3.frac (13296137884921216870972847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296137884921216870972847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296137884921216870972847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH5)) = q11EdgeS000G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 4 1 q11EdgeS000G030082F01AtanH5 q11EdgeS000G030082F01AtanH4 q11EdgeS000G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50e32dff48503abd : q11EdgeS000G030082F01AtanH3 = N3.frac (144667502155267493031095667918256103694094326239215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanH3_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 3 3 = q11EdgeS000G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH3 = N3.frac (144667502155267493031095667918256103694094326239215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50e32dff48503abd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH4 = N3.frac (13296137884921216870972847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ee1ccc3e668474c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-227347871078227866121 : Int) * (13296137884921216870972847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3022848641699410152732931522273607406142216487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH4) = N3.frac (-3022848641699410152732931522273607406142216487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3022848641699410152732931522273607406142216487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144667502155267493031095667918256103694094326239215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH4)) = N3.frac (144667502155267493031095667918256103694094326239215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144667502155267493031095667918256103694094326239215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144667502155267493031095667918256103694094326239215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH4)) = q11EdgeS000G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 3 2 q11EdgeS000G030082F01AtanH4 q11EdgeS000G030082F01AtanH3 q11EdgeS000G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2bfcd0c050a238d : q11EdgeS000G030082F01AtanH2 = N3.frac (1224260566648274315371391224608350939570409040566827749621009837453584829693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanH2_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 2 4 = q11EdgeS000G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH2 = N3.frac (1224260566648274315371391224608350939570409040566827749621009837453584829693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2bfcd0c050a238d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH3 = N3.frac (144667502155267493031095667918256103694094326239215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50e32dff48503abd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-227347871078227866121 : Int) * (144667502155267493031095667918256103694094326239215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-32889848629205005966788681298318379607459993595237671452652008440135015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH3) = N3.frac (-32889848629205005966788681298318379607459993595237671452652008440135015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-32889848629205005966788681298318379607459993595237671452652008440135015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224260566648274315371391224608350939570409040566827749621009837453584829693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH3)) = N3.frac (1224260566648274315371391224608350939570409040566827749621009837453584829693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224260566648274315371391224608350939570409040566827749621009837453584829693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224260566648274315371391224608350939570409040566827749621009837453584829693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH3)) = q11EdgeS000G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 2 3 q11EdgeS000G030082F01AtanH3 q11EdgeS000G030082F01AtanH2 q11EdgeS000G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44db6ef5440fc8c1 : q11EdgeS000G030082F01AtanH1 = N3.frac (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanH1_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 1 5 = q11EdgeS000G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH1 = N3.frac (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44db6ef5440fc8c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH2 = N3.frac (1224260566648274315371391224608350939570409040566827749621009837453584829693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2bfcd0c050a238d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-227347871078227866121 : Int) * (1224260566648274315371391224608350939570409040566827749621009837453584829693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-278333033472510063128649170061347520044358467931319441778727502566148638401744139211740589530853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH2) = N3.frac (-278333033472510063128649170061347520044358467931319441778727502566148638401744139211740589530853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-278333033472510063128649170061347520044358467931319441778727502566148638401744139211740589530853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH2)) = N3.frac (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH2)) = q11EdgeS000G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 1 4 q11EdgeS000G030082F01AtanH2 q11EdgeS000G030082F01AtanH1 q11EdgeS000G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcff54942645bd8b : q11EdgeS000G030082F01AtanH0 = N3.frac (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanH0_exact : hsum (-q11EdgeS000G030082F01AtanDown ^ 2) 0 6 = q11EdgeS000G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge8 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (-227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F01AtanH0 = N3.frac (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcff54942645bd8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F01AtanH1 = N3.frac (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44db6ef5440fc8c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-227347871078227866121 : Int) * (2466786693455178635103121421455771344846079364854002629847054329532097634638238091137309469822214427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-560818703161135955820056501803449829500412263983996943629668487879112108195989635545952138293031240317332596867110727667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH1) = N3.frac (-560818703161135955820056501803449829500412263983996943629668487879112108195989635545952138293031240317332596867110727667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-560818703161135955820056501803449829500412263983996943629668487879112108195989635545952138293031240317332596867110727667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH1)) = N3.frac (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F01AtanDown ^ 2)) * q11EdgeS000G030082F01AtanH1)) = q11EdgeS000G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F01AtanDown ^ 2) 0 5 q11EdgeS000G030082F01AtanH1 q11EdgeS000G030082F01AtanH0 q11EdgeS000G030082F01AtanH1_exact hBridge33
theorem q11EdgeS000G030082F01AtanP0_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_377596778a4b1e0f : q11EdgeS000G030082F01AtanP1 = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP1_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP1 = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_377596778a4b1e0f
  have hBridge2 : q11EdgeS000G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP0 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227347871078227866121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (227347871078227866121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP0 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 0 q11EdgeS000G030082F01AtanP0 q11EdgeS000G030082F01AtanP1 q11EdgeS000G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42d26c772b827022 : q11EdgeS000G030082F01AtanP2 = N3.frac (51687054483802518637084355819845099586641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP2_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP2 = N3.frac (51687054483802518637084355819845099586641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42d26c772b827022
  have hBridge2 : q11EdgeS000G030082F01AtanP1 = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_377596778a4b1e0f
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227347871078227866121 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51687054483802518637084355819845099586641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP1 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (51687054483802518637084355819845099586641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51687054483802518637084355819845099586641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51687054483802518637084355819845099586641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP1 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 1 q11EdgeS000G030082F01AtanP1 q11EdgeS000G030082F01AtanP2 q11EdgeS000G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d99fd04d7c05232 : q11EdgeS000G030082F01AtanP3 = N3.frac (11750941799196874574926686133992685313664181036732664588089561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP3_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP3 = N3.frac (11750941799196874574926686133992685313664181036732664588089561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d99fd04d7c05232
  have hBridge2 : q11EdgeS000G030082F01AtanP2 = N3.frac (51687054483802518637084355819845099586641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42d26c772b827022
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51687054483802518637084355819845099586641 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11750941799196874574926686133992685313664181036732664588089561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP2 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (11750941799196874574926686133992685313664181036732664588089561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11750941799196874574926686133992685313664181036732664588089561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11750941799196874574926686133992685313664181036732664588089561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP2 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 2 q11EdgeS000G030082F01AtanP2 q11EdgeS000G030082F01AtanP3 q11EdgeS000G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98b3a9fba1d27555 : q11EdgeS000G030082F01AtanP4 = N3.frac (2671551601211570046326848043217451321914685621570348536353883519339298789065662881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP4_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP4 = N3.frac (2671551601211570046326848043217451321914685621570348536353883519339298789065662881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98b3a9fba1d27555
  have hBridge2 : q11EdgeS000G030082F01AtanP3 = N3.frac (11750941799196874574926686133992685313664181036732664588089561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d99fd04d7c05232
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11750941799196874574926686133992685313664181036732664588089561 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2671551601211570046326848043217451321914685621570348536353883519339298789065662881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP3 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (2671551601211570046326848043217451321914685621570348536353883519339298789065662881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2671551601211570046326848043217451321914685621570348536353883519339298789065662881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2671551601211570046326848043217451321914685621570348536353883519339298789065662881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP3 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 3 q11EdgeS000G030082F01AtanP3 q11EdgeS000G030082F01AtanP4 q11EdgeS000G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e507542ee720a9b6 : q11EdgeS000G030082F01AtanP5 = N3.frac (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP5_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP5 = N3.frac (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e507542ee720a9b6
  have hBridge2 : q11EdgeS000G030082F01AtanP4 = N3.frac (2671551601211570046326848043217451321914685621570348536353883519339298789065662881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98b3a9fba1d27555
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2671551601211570046326848043217451321914685621570348536353883519339298789065662881 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP4 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP4 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 4 q11EdgeS000G030082F01AtanP4 q11EdgeS000G030082F01AtanP5 q11EdgeS000G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d69ee1802500cf2 : q11EdgeS000G030082F01AtanP6 = N3.frac (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanP6_exact : (q11EdgeS000G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G030082F01AtanP6 = N3.frac (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d69ee1802500cf2
  have hBridge2 : q11EdgeS000G030082F01AtanP5 = N3.frac (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e507542ee720a9b6
  have hBridge3 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15078059261 : Int) * (15078059261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (227347871078227866121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F01AtanDown ^ 2) = (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanDown) := pow_two q11EdgeS000G030082F01AtanDown
  have hBridge10 : (q11EdgeS000G030082F01AtanDown ^ 2) = N3.frac (227347871078227866121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (607371569011081251594702155746273984616165023799906916656030415788976807756259515244122445532987154601 : Int) * (227347871078227866121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F01AtanP5 * (q11EdgeS000G030082F01AtanDown ^ 2)) = N3.frac (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F01AtanP5 * (q11EdgeS000G030082F01AtanDown ^ 2)) = q11EdgeS000G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F01AtanDown ^ 2) 5 q11EdgeS000G030082F01AtanP5 q11EdgeS000G030082F01AtanP6 q11EdgeS000G030082F01AtanP5_exact hBridge19
def q11EdgeS000G030082F01AtanSeries : QI := ⟨((2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Rat) / (45045 * 2 ^ 520)), ((2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082F01AtanShifted : QI := ⟨((2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Rat) / (45045 * 2 ^ 520)), ((2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082F01AtanPositive : QI := ⟨((4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G030082F01AtanValue : QI := ⟨((214003963999 : Rat) / 137438953472), ((856015855997 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_50827b23b98d4621 : q11EdgeS000G030082F01AtanSeries.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eed499824958126 : q11EdgeS000G030082F01AtanSeries.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanSeries_exact : atser q11EdgeS000G030082F01AtanRatio = q11EdgeS000G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082F01AtanRatio q11EdgeS000G030082F01AtanDown q11EdgeS000G030082F01AtanUp q11EdgeS000G030082F01AtanH0 q11EdgeS000G030082F01AtanP6 q11EdgeS000G030082F01AtanSeries
    q11EdgeS000G030082F01AtanDown_exact q11EdgeS000G030082F01AtanUp_exact q11EdgeS000G030082F01AtanH0_exact q11EdgeS000G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01AtanDown = N3.frac (15078059261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082F01AtanUp = N3.frac (7539029631) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082F01AtanH0 = N3.frac (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcff54942645bd8b
  have hBridge7 : q11EdgeS000G030082F01AtanP6 = N3.frac (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d69ee1802500cf2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15078059261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15078059261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15078059261 : Int) * (8946935008867977127201939874488632694722930159889275475014605001925464898180158749756175196977384554685087158288702953820173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (134902416268026919649143384541698505841894462926374700810624139059539178839735764683211278920723352392327839365627150484526314831272153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) = N3.frac (134902416268026919649143384541698505841894462926374700810624139059539178839735764683211278920723352392327839365627150484526314831272153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15078059261 : Int) * (138084633168112279744371466503229284577761482458711738554184851309298514885405930018973907013487659170170838090339757172721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) = N3.frac (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat)) = N3.frac (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134902416268026919649143384541698505841894462926374700810624139059539178839735764683211278920723352392327839365627150484526314831272153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) - ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat))) = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134902416268026919649143384541698505841894462926374700810624139059539178839735764683211278920723352392327839365627150484526314831272153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2082048281942243129487442903133167600734120995235667579636337647590076447781441236866907424362070451260005980220178930274637050619181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2120131184012638265658472539043557506971860798374315372109685912035597416172056004092485759129226380006022574279777111391522350938349364551836292325821252382229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) + ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat))) = N3.frac (2120131184012638265658472539043557506971860798374315372109685912035597416172056004092485759129226380006022574279777111391522350938349364551836292325821252382229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7539029631 : Int) * 1099511627776 - (15078059261 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082F01AtanUp - q11EdgeS000G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2120131184012638265658472539043557506971860798374315372109685912035597416172056004092485759129226380006022574279777111391522350938349364551836292325821252382229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) + ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F01AtanUp - q11EdgeS000G030082F01AtanDown)) = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082F01AtanSeries.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50827b23b98d4621
  have hBridge52 : q11EdgeS000G030082F01AtanSeries.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eed499824958126
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) - ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat))) = q11EdgeS000G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanH0) + ((q11EdgeS000G030082F01AtanDown * q11EdgeS000G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F01AtanUp - q11EdgeS000G030082F01AtanDown)) = q11EdgeS000G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c5e4085d01eed05e : q11EdgeS000G030082F01AtanShifted.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5e51bf70715f921 : q11EdgeS000G030082F01AtanShifted.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanShifted_exact : atanS q11EdgeS000G030082F01AtanReduced = q11EdgeS000G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082F01AtanReduced q11EdgeS000G030082F01AtanRatio q11EdgeS000G030082F01AtanIndex q11EdgeS000G030082F01AtanSeries q11EdgeS000G030082F01AtanShifted
    q11EdgeS000G030082F01AtanIndex_exact q11EdgeS000G030082F01AtanRatio_exact q11EdgeS000G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01AtanSeries.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50827b23b98d4621
  have hBridge5 : q11EdgeS000G030082F01AtanSeries.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eed499824958126
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082F01AtanSeries.lo) = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082F01AtanSeries.hi) = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082F01AtanShifted.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5e4085d01eed05e
  have hBridge17 : q11EdgeS000G030082F01AtanShifted.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e51bf70715f921
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082F01AtanSeries.lo) = q11EdgeS000G030082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082F01AtanSeries.hi) = q11EdgeS000G030082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_965fb1ec48c7b94f : q11EdgeS000G030082F01AtanPositive.lo = N3.frac (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fad5fd3e44150717 : q11EdgeS000G030082F01AtanPositive.hi = N3.frac (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F01AtanPositive_exact : atanP q11EdgeS000G030082F01AtanMagnitude = q11EdgeS000G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082F01AtanMagnitude q11EdgeS000G030082F01AtanReduced q11EdgeS000G030082F01AtanShifted q11EdgeS000G030082F01AtanPositive
    q11EdgeS000G030082F01AtanReduced_exact q11EdgeS000G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01AtanMagnitude = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (31257111495925918549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30828469753925918548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082F01AtanShifted.lo = N3.frac (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5e4085d01eed05e
  have hBridge24 : q11EdgeS000G030082F01AtanShifted.hi = N3.frac (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e51bf70715f921
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2120131184153257429107456409106141554187893974616760975446029537526048141418380874067622101487545568418517570120671515503886112266674818616309833137443093360149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F01AtanShifted.hi) = N3.frac (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2120131184012638265658458110448963647226973450394996659258212824577100432995729124272587959899443254618251086611326282243295119096906438711849489091060461457899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F01AtanShifted.lo) = N3.frac (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082F01AtanPositive.lo = N3.frac (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965fb1ec48c7b94f
  have hBridge46 : q11EdgeS000G030082F01AtanPositive.hi = N3.frac (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fad5fd3e44150717
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F01AtanShifted.hi) = q11EdgeS000G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F01AtanShifted.lo) = q11EdgeS000G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082F01AtanValue_exact : atanI q11EdgeS000G030082F01AtanArgument = q11EdgeS000G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082F01AtanArgument q11EdgeS000G030082F01AtanMagnitude q11EdgeS000G030082F01AtanPositive q11EdgeS000G030082F01AtanValue
    q11EdgeS000G030082F01AtanMagnitude_exact q11EdgeS000G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01AtanArgument = N3.frac (31257111495925918549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (31257111495925918549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31257111495925918549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F01AtanPositive.lo = N3.frac (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965fb1ec48c7b94f
  have hBridge10 : q11EdgeS000G030082F01AtanPositive.hi = N3.frac (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fad5fd3e44150717
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712031711992 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 460459989510789719734066109394295435702632053293283142974169090745709792264023373003280879442775409882795489531954179205492138839345157067375055999062390720112748749737951232 rfl
  have hInt13 : (4591836302537320763765829069332499293700112828224145455325915582126705434975536276374618412030525688673141838547793894724638347359320938074487354563236967913471974028216311807 : Int) * 1099511627776 < ((1712031711992 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2488537609142844490960816488477688640529340765986913925871328102772097144916947933491057146733631645294438324198564688766711687582842993534368614506206447679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G030082F01AtanPositive.lo) = N3.frac (1712031711992) 1099511627776 := root129_rdn_cert (1712031711992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712031711994 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 460460005723378059310025616007451917895078252855048561584574522409595260408624373214435978656627935395446514856039529871905184617138508398804936443778557625878453218101428223 rfl
  have hInt17 : (4591836302540002861472090901095931533108402162100913905297449757917231552087468759400981138687028810163046589963873097077791037751554624865529029061222821536930712217168437249 : Int) * 1099511627776 ≤ (1712031711994 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2488537592930256151384856981864532158336894566425148507260922671108211676772346933279902047519779119781787298874479338100298641805049642202938734061490280774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G030082F01AtanPositive.hi) = N3.frac (1712031711994) 1099511627776 := root129_rup_cert (1712031711994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082F01AtanValue.lo = N3.frac (214003963999) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G030082F01AtanValue.hi = N3.frac (856015855997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712031711992 : Int) * 137438953472 = (214003963999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082F01AtanPositive.lo) = q11EdgeS000G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712031711994 : Int) * 549755813888 = (856015855997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082F01AtanPositive.hi) = q11EdgeS000G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082F01 : EV := ⟨⟨((1647473735923 : Rat) / 1099511627776), ((205934216991 : Rat) / 137438953472)⟩, ⟨((1497921979993 : Rat) / 1099511627776), ((748960989997 : Rat) / 549755813888)⟩, ⟨((214003963999 : Rat) / 137438953472), ((856015855997 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G030082F01AtU_exact : edge q11EdgeS000G030082F01U q11EdgeS000G030082Y = q11EdgeS000G030082F01 := by
  refine q11Edge082_exact q11EdgeS000G030082F01U q11EdgeS000G030082Y q11EdgeS000G030082F01LogArgument q11EdgeS000G030082F01AtanArgument q11EdgeS000G030082F01LogValue q11EdgeS000G030082F01AtanValue q11EdgeS000G030082F01
    q11EdgeS000G030082F01LogArgument_exact q11EdgeS000G030082F01AtanArgument_exact q11EdgeS000G030082F01LogValue_exact q11EdgeS000G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F01U = N3.frac (31257111495925918549) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (31257111495925918549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31257111495925918549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082F01LogValue.lo = N3.frac (1497921979993) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G030082F01LogValue.hi = N3.frac (748960989997) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497921979993 : Int) * (1099511627776 : Int) = (1497921979993 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) = N3.frac (1497921979993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748960989997 : Int) * (549755813888 : Int) = (748960989997 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) = N3.frac (748960989997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082F01AtanValue.lo = N3.frac (214003963999) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G030082F01AtanValue.hi = N3.frac (856015855997) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497921979993 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398410352217 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (398410352217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31257111495925918549 : Int) * (398410352217 : Int) * (8800908371525008368735354880000 : Int) = (12453156800377884969646343573133 : Int) * 8004379534691005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (12453156800377884969646343573133) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1718927416313478197018624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (214003963999 : Int) * (1718927416313478197018624 : Int) = (143329737380369759778125 : Int) * 1600875906938201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.lo) = N3.frac (143329737380369759778125) (1718927416313478197018624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1718927416313478197018624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12453156800377884969646343573133 : Int) * 1718927416313478197018624 + (143329737380369759778125 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (13187005055765378139710343573133 : Int) * 8800908371525008368735354880000 * 1718927416313478197018624 := rfl
  have hBridge57 : ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.lo)) = N3.frac (13187005055765378139710343573133) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748960989997 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199205176109 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (199205176109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31257111495925918549 : Int) * (199205176109 : Int) * (4400454185762504184367677440000 : Int) = (6226578400204571040571134745841 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (6226578400204571040571134745841) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (856015855997 : Int) * (6875709665253912788074496 : Int) = (573318949522148791834375 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.hi) = N3.frac (573318949522148791834375) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6226578400204571040571134745841 : Int) * 6875709665253912788074496 + (573318949522148791834375 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (6593502527898746267345134745841 : Int) * 4400454185762504184367677440000 * 6875709665253912788074496 := rfl
  have hBridge77 : ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.hi)) = N3.frac (6593502527898746267345134745841) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1647473735923 : Int) * 8800908371525008368735354880000 ≤ (13187005055765378139710343573133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2620961872811552192875575902208 rfl
  have hInt80 : (13187005055765378139710343573133 : Int) * 1099511627776 < ((1647473735923 : Int)+1) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6179946498713456175859778977791 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.lo))) = N3.frac (1647473735923) 1099511627776 := root129_rdn_cert (1647473735923 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1647473735928 : Int)-1) * 4400454185762504184367677440000 < (6593502527898746267345134745841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1363739543065634132818569199615 rfl
  have hInt84 : (6593502527898746267345134745841 : Int) * 1099511627776 ≤ (1647473735928 : Int) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3036714642696870051549108240384 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.hi))) = N3.frac (1647473735928) 1099511627776 := root129_rup_cert (1647473735928 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082F01.g.lo = N3.frac (1647473735923) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1647473735923 : Int) * 1099511627776 = (1647473735923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.lo))) = q11EdgeS000G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082F01.g.hi = N3.frac (205934216991) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1647473735928 : Int) * 137438953472 = (205934216991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F01AtanValue.hi))) = q11EdgeS000G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082F01.l.lo = N3.frac (1497921979993) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497921979993 : Int) * 1099511627776 = (1497921979993 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.lo) = q11EdgeS000G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082F01.l.hi = N3.frac (748960989997) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748960989997 : Int) * 549755813888 = (748960989997 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F01LogValue.hi) = q11EdgeS000G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082F01.a.lo = N3.frac (214003963999) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214003963999 : Int) * 137438953472 = (214003963999 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G030082F01AtanValue.lo = q11EdgeS000G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082F01.a.hi = N3.frac (856015855997) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856015855997 : Int) * 549755813888 = (856015855997 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G030082F01AtanValue.hi = q11EdgeS000G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082F01_exact : edge (q11EdgeS000G030082X + frequencyEdge 1) q11EdgeS000G030082Y = q11EdgeS000G030082F01 := by
  rw [q11EdgeS000G030082F01U_exact]
  exact q11EdgeS000G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
