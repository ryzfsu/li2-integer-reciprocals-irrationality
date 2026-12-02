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
def q11EdgeS000G030082E0U : Rat := ((19250542193889411049 : Rat) / 8004379534691005000)
def q11EdgeS000G030082E0LogArgument : Rat := ((370767108501701333665180832928083280401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082E0AtanArgument : Rat := ((19250542193889411049 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082E0U_exact : q11EdgeS000G030082X = q11EdgeS000G030082E0U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082E0U = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19250542193889411049 : Int) * 8004379534691005000 = (19250542193889411049 : Int) * 8004379534691005000 := rfl
  have hBridge6 : q11EdgeS000G030082X = q11EdgeS000G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G030082E0LogArgument_exact : q11EdgeS000G030082E0U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082E0LogArgument := by
  have hBridge1 : q11EdgeS000G030082E0U = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19250542193889411049 : Int) * (19250542193889411049 : Int) * (64070091735380189716260827910025000000 : Int) = (370583374758716539101180832928083280401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082E0U * q11EdgeS000G030082E0U) = N3.frac (370583374758716539101180832928083280401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0U ^ 2) = (q11EdgeS000G030082E0U * q11EdgeS000G030082E0U) := pow_two q11EdgeS000G030082E0U
  have hBridge8 : (q11EdgeS000G030082E0U ^ 2) = N3.frac (370583374758716539101180832928083280401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((370583374758716539101180832928083280401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082E0U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082E0LogArgument = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 = (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082E0U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082E0AtanArgument_exact : q11EdgeS000G030082E0U / q11EdgeS000G030082Y = q11EdgeS000G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G030082E0U = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19250542193889411049 : Int) * 1600875906938201 * (428641742000000000 : Int) = (19250542193889411049 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082E0U / q11EdgeS000G030082Y) = N3.frac (19250542193889411049) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082E0AtanArgument = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19250542193889411049 : Int) * 428641742000000000 = (19250542193889411049 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082E0U / q11EdgeS000G030082Y) = q11EdgeS000G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082E0LogK : Int := 3
def q11EdgeS000G030082E0LogDown : Rat := ((795345253831 : Rat) / 1099511627776)
def q11EdgeS000G030082E0LogUp : Rat := ((99418156729 : Rat) / 137438953472)
def q11EdgeS000G030082E0LogY : Rat := ((-304166373945 : Rat) / 1894856881607)
theorem q11EdgeS000G030082E0LogK_exact : logRed q11EdgeS000G030082E0LogArgument = q11EdgeS000G030082E0LogK := by
  have hBridge1 : q11EdgeS000G030082E0LogArgument = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25700175126491473356949809208526879601 : Int) * 370767108501701333665180832928083280401 + (-148724301176155424615602974822992420018 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082E0LogArgument.num = (370767108501701333665180832928083280401 : Int) ∧ q11EdgeS000G030082E0LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (25700175126491473356949809208526879601) (-148724301176155424615602974822992420018) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 370767108501701333665180832928083280401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (370767108501701333665180832928083280401 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 370767108501701333665180832928083280401 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (512560733883041517730086623280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (370767108501701333665180832928083280401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082E0LogArgument / pow2z (3 : Int)) = N3.frac (370767108501701333665180832928083280401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (512560733883041517730086623280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512560733883041517730086623280199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (370767108501701333665180832928083280401 : Int) * 3 ≤ (4 : Int) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 937941610027062069924803994336550158797 rfl
  have hBridge42 : (q11EdgeS000G030082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (512560733883041517730086623280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512560733883041517730086623280199999999 rfl
  have hInt45 : (2 : Int) * 512560733883041517730086623280200000000 ≤ (370767108501701333665180832928083280401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87179857739020965535369252223849841203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 370767108501701333665180832928083280401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G030082E0LogDown_exact : rdn (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK) = q11EdgeS000G030082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogArgument = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512560733883041517730086623280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370767108501701333665180832928083280401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK) = N3.frac (370767108501701333665180832928083280401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512560733883041517730086623280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795345253831 : Int) * 512560733883041517730086623280200000000 ≤ (370767108501701333665180832928083280401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495143658245853447744005140947148018176 rfl
  have hInt18 : (370767108501701333665180832928083280401 : Int) * 1099511627776 < ((795345253831 : Int)+1) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17417075637188069986081482333051981823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK)) = N3.frac (795345253831) 1099511627776 := root129_rdn_cert (795345253831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082E0LogDown = N3.frac (795345253831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795345253831 : Int) * 1099511627776 = (795345253831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK)) = q11EdgeS000G030082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082E0LogUp_exact : rup (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK) = q11EdgeS000G030082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogArgument = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512560733883041517730086623280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370767108501701333665180832928083280401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (370767108501701333665180832928083280401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK) = N3.frac (370767108501701333665180832928083280401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512560733883041517730086623280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795345253832 : Int)-1) * 512560733883041517730086623280200000000 < (370767108501701333665180832928083280401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495143658245853447744005140947148018175 rfl
  have hInt18 : (370767108501701333665180832928083280401 : Int) * 1099511627776 ≤ (795345253832 : Int) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17417075637188069986081482333051981824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK)) = N3.frac (795345253832) 1099511627776 := root129_rup_cert (795345253832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082E0LogUp = N3.frac (99418156729) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795345253832 : Int) * 137438953472 = (99418156729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082E0LogArgument / pow2z q11EdgeS000G030082E0LogK)) = q11EdgeS000G030082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082E0LogY_exact : logCoordinate q11EdgeS000G030082E0LogDown = q11EdgeS000G030082E0LogY := by
  have hBridge1 : q11EdgeS000G030082E0LogDown = N3.frac (795345253831) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795345253831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304166373945 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082E0LogDown - (1 : Rat)) = N3.frac (-304166373945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795345253831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894856881607 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082E0LogDown + (1 : Rat)) = N3.frac (1894856881607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304166373945 : Int) * 1099511627776 * (1894856881607 : Int) = (-304166373945 : Int) * 1099511627776 * (1894856881607 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082E0LogDown - (1 : Rat)) / (q11EdgeS000G030082E0LogDown + (1 : Rat))) = N3.frac (-304166373945) (1894856881607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082E0LogDown = ((q11EdgeS000G030082E0LogDown - (1 : Rat)) / (q11EdgeS000G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082E0LogDown = N3.frac (-304166373945) (1894856881607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt23 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304166373945 : Int) * 1894856881607 = (-304166373945 : Int) * 1894856881607 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082E0LogDown = q11EdgeS000G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082E0LogH0 : Rat := ((6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164 : Rat) / 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739)
def q11EdgeS000G030082E0LogH1 : Rat := ((1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371 : Rat) / 5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633)
def q11EdgeS000G030082E0LogH2 : Rat := ((518719265720703086116892436951297954943918243958157437725458088740733602464 : Rat) / 2545781753253255031059837935434224189976389378093712374855726326085905366695)
def q11EdgeS000G030082E0LogH3 : Rat := ((144709130329346751454825333532323818178264102973911 : Rat) / 992650529150088685190607437957912905716232337215277)
def q11EdgeS000G030082E0LogH4 : Rat := ((40327963266857094737694164 : Rat) / 355457777575567037075342451)
def q11EdgeS000G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082E0LogP1 : Rat := ((92517183038849574863025 : Rat) / 3590482601773404414902449)
def q11EdgeS000G030082E0LogP2 : Rat := ((8559429157443995455658657184187783947512150625 : Rat) / 12891565313637515392085810882570297476834186197601)
def q11EdgeS000G030082E0LogP3 : Rat := ((791894274067312123659219873157144812973991592845237027906757543140625 : Rat) / 46286940968241000564724326098804076181388897783522043179195024110652824849)
def q11EdgeS000G030082E0LogP4 : Rat := ((73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625 : Rat) / 166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201)
def q11EdgeS000G030082E0LogP5 : Rat := ((6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625 : Rat) / 596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249)
def q11EdgeS000G030082E0LogP6 : Rat := ((627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625 : Rat) / 2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801)
theorem q11EdgeS000G030082E0LogH6_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 6 0 = q11EdgeS000G030082E0LogH6 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082E0LogH5_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 5 1 = q11EdgeS000G030082E0LogH5 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590482601773404414902449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH6)) = q11EdgeS000G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 5 0 q11EdgeS000G030082E0LogH6 q11EdgeS000G030082E0LogH5 q11EdgeS000G030082E0LogH6_exact hBridge32
theorem q11EdgeS000G030082E0LogH4_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 4 2 = q11EdgeS000G030082E0LogH4 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH4 = N3.frac (40327963266857094737694164) (355457777575567037075342451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39495308619507448563926939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (1 : Int) * (39495308619507448563926939 : Int) = (92517183038849574863025 : Int) * 3590482601773404414902449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH5) = N3.frac (92517183038849574863025) (39495308619507448563926939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39495308619507448563926939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355457777575567037075342451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39495308619507448563926939 + (92517183038849574863025 : Int) * 9) * (355457777575567037075342451 : Int) = (40327963266857094737694164 : Int) * 9 * 39495308619507448563926939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH5)) = N3.frac (40327963266857094737694164) (355457777575567037075342451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355457777575567037075342451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355457777575567037075342451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40327963266857094737694164 : Int) * 355457777575567037075342451 = (40327963266857094737694164 : Int) * 355457777575567037075342451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH5)) = q11EdgeS000G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 4 1 q11EdgeS000G030082E0LogH5 q11EdgeS000G030082E0LogH4 q11EdgeS000G030082E0LogH5_exact hBridge32
theorem q11EdgeS000G030082E0LogH3_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 3 3 = q11EdgeS000G030082E0LogH3 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH3 = N3.frac (144709130329346751454825333532323818178264102973911) (992650529150088685190607437957912905716232337215277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH4 = N3.frac (40327963266857094737694164) (355457777575567037075342451) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355457777575567037075342451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141807218450012669312943919708273272245176048173611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (40327963266857094737694164 : Int) * (141807218450012669312943919708273272245176048173611 : Int) = (414558839904868877411630546292935133298293542900 : Int) * 3590482601773404414902449 * 355457777575567037075342451 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH4) = N3.frac (414558839904868877411630546292935133298293542900) (141807218450012669312943919708273272245176048173611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141807218450012669312943919708273272245176048173611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (992650529150088685190607437957912905716232337215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141807218450012669312943919708273272245176048173611 + (414558839904868877411630546292935133298293542900 : Int) * 7) * (992650529150088685190607437957912905716232337215277 : Int) = (144709130329346751454825333532323818178264102973911 : Int) * 7 * 141807218450012669312943919708273272245176048173611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH4)) = N3.frac (144709130329346751454825333532323818178264102973911) (992650529150088685190607437957912905716232337215277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (992650529150088685190607437957912905716232337215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (992650529150088685190607437957912905716232337215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144709130329346751454825333532323818178264102973911 : Int) * 992650529150088685190607437957912905716232337215277 = (144709130329346751454825333532323818178264102973911 : Int) * 992650529150088685190607437957912905716232337215277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH4)) = q11EdgeS000G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 3 2 q11EdgeS000G030082E0LogH4 q11EdgeS000G030082E0LogH3 q11EdgeS000G030082E0LogH4_exact hBridge32
theorem q11EdgeS000G030082E0LogH2_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 2 4 = q11EdgeS000G030082E0LogH2 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH2 = N3.frac (518719265720703086116892436951297954943918243958157437725458088740733602464) (2545781753253255031059837935434224189976389378093712374855726326085905366695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH3 = N3.frac (144709130329346751454825333532323818178264102973911) (992650529150088685190607437957912905716232337215277) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (992650529150088685190607437957912905716232337215277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509156350650651006211967587086844837995277875618742474971145265217181073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (144709130329346751454825333532323818178264102973911 : Int) * (509156350650651006211967587086844837995277875618742474971145265217181073339 : Int) = (1912583014010415980984969972890623389728073667882992550862564704710505825 : Int) * 3590482601773404414902449 * 992650529150088685190607437957912905716232337215277 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH3) = N3.frac (1912583014010415980984969972890623389728073667882992550862564704710505825) (509156350650651006211967587086844837995277875618742474971145265217181073339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509156350650651006211967587086844837995277875618742474971145265217181073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2545781753253255031059837935434224189976389378093712374855726326085905366695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509156350650651006211967587086844837995277875618742474971145265217181073339 + (1912583014010415980984969972890623389728073667882992550862564704710505825 : Int) * 5) * (2545781753253255031059837935434224189976389378093712374855726326085905366695 : Int) = (518719265720703086116892436951297954943918243958157437725458088740733602464 : Int) * 5 * 509156350650651006211967587086844837995277875618742474971145265217181073339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH3)) = N3.frac (518719265720703086116892436951297954943918243958157437725458088740733602464) (2545781753253255031059837935434224189976389378093712374855726326085905366695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2545781753253255031059837935434224189976389378093712374855726326085905366695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2545781753253255031059837935434224189976389378093712374855726326085905366695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518719265720703086116892436951297954943918243958157437725458088740733602464 : Int) * 2545781753253255031059837935434224189976389378093712374855726326085905366695 = (518719265720703086116892436951297954943918243958157437725458088740733602464 : Int) * 2545781753253255031059837935434224189976389378093712374855726326085905366695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH3)) = q11EdgeS000G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 2 3 q11EdgeS000G030082E0LogH3 q11EdgeS000G030082E0LogH2 q11EdgeS000G030082E0LogH3_exact hBridge32
theorem q11EdgeS000G030082E0LogH1_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 1 5 = q11EdgeS000G030082E0LogH1 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH1 = N3.frac (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371) (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH2 = N3.frac (518719265720703086116892436951297954943918243958157437725458088740733602464) (2545781753253255031059837935434224189976389378093712374855726326085905366695) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2545781753253255031059837935434224189976389378093712374855726326085905366695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (518719265720703086116892436951297954943918243958157437725458088740733602464 : Int) * (1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211 : Int) = (9598089050491987450690221831095112252096623721970366248586968505482217729771260570136673520498720 : Int) * 3590482601773404414902449 * 2545781753253255031059837935434224189976389378093712374855726326085905366695 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH2) = N3.frac (9598089050491987450690221831095112252096623721970366248586968505482217729771260570136673520498720) (1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211 + (9598089050491987450690221831095112252096623721970366248586968505482217729771260570136673520498720 : Int) * 3) * (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 : Int) = (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371 : Int) * 3 * 1828117018593601236596045439077475168191588068606935823247653986652045928639588058946620160799707211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH2)) = N3.frac (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371) (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371 : Int) * 5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 = (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371 : Int) * 5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH2)) = q11EdgeS000G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 1 4 q11EdgeS000G030082E0LogH2 q11EdgeS000G030082E0LogH1 q11EdgeS000G030082E0LogH2_exact hBridge32
theorem q11EdgeS000G030082E0LogH0_exact : hsum (q11EdgeS000G030082E0LogY ^ 2) 0 6 = q11EdgeS000G030082E0LogH0 := by
  have hBridge1 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt2 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge6 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge8 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E0LogH0 = N3.frac (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164) (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E0LogH1 = N3.frac (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371) (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633) := rfl
  have hInt19 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92517183038849574863025 : Int) * (1856911285745077198948116104570760504947877939772846921993414892168492581828901840657030181361203371 : Int) * (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) = (57265400436727604191253216436070998157582209478685997353288869677598103082191915540343196451915718353027618786655497752425 : Int) * 3590482601773404414902449 * 5484351055780803709788136317232425504574764205820807469742961959956137785918764176839860482399121633 := rfl
  have hBridge23 : ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH1) = N3.frac (57265400436727604191253216436070998157582209478685997353288869677598103082191915540343196451915718353027618786655497752425) (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 + (57265400436727604191253216436070998157582209478685997353288869677598103082191915540343196451915718353027618786655497752425 : Int) * 1) * (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) = (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164 : Int) * 1 * 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH1)) = N3.frac (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164) (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164 : Int) * 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 = (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164 : Int) * 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082E0LogY ^ 2) * q11EdgeS000G030082E0LogH1)) = q11EdgeS000G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 0 5 q11EdgeS000G030082E0LogH1 q11EdgeS000G030082E0LogH0 q11EdgeS000G030082E0LogH1_exact hBridge32
theorem q11EdgeS000G030082E0LogP0_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082E0LogP0 := by
  have hBridge1 : q11EdgeS000G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082E0LogP1_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082E0LogP1 := by
  have hBridge1 : q11EdgeS000G030082E0LogP1 = N3.frac (92517183038849574863025) (3590482601773404414902449) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92517183038849574863025 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP0 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92517183038849574863025 : Int) * 3590482601773404414902449 = (92517183038849574863025 : Int) * 3590482601773404414902449 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP0 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 0 q11EdgeS000G030082E0LogP0 q11EdgeS000G030082E0LogP1 q11EdgeS000G030082E0LogP0_exact hBridge19
theorem q11EdgeS000G030082E0LogP2_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082E0LogP2 := by
  have hBridge1 : q11EdgeS000G030082E0LogP2 = N3.frac (8559429157443995455658657184187783947512150625) (12891565313637515392085810882570297476834186197601) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP1 = N3.frac (92517183038849574863025) (3590482601773404414902449) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12891565313637515392085810882570297476834186197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92517183038849574863025 : Int) * (92517183038849574863025 : Int) * (12891565313637515392085810882570297476834186197601 : Int) = (8559429157443995455658657184187783947512150625 : Int) * 3590482601773404414902449 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP1 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (8559429157443995455658657184187783947512150625) (12891565313637515392085810882570297476834186197601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12891565313637515392085810882570297476834186197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12891565313637515392085810882570297476834186197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8559429157443995455658657184187783947512150625 : Int) * 12891565313637515392085810882570297476834186197601 = (8559429157443995455658657184187783947512150625 : Int) * 12891565313637515392085810882570297476834186197601 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP1 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 1 q11EdgeS000G030082E0LogP1 q11EdgeS000G030082E0LogP2 q11EdgeS000G030082E0LogP1_exact hBridge19
theorem q11EdgeS000G030082E0LogP3_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082E0LogP3 := by
  have hBridge1 : q11EdgeS000G030082E0LogP3 = N3.frac (791894274067312123659219873157144812973991592845237027906757543140625) (46286940968241000564724326098804076181388897783522043179195024110652824849) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP2 = N3.frac (8559429157443995455658657184187783947512150625) (12891565313637515392085810882570297476834186197601) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (12891565313637515392085810882570297476834186197601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46286940968241000564724326098804076181388897783522043179195024110652824849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8559429157443995455658657184187783947512150625 : Int) * (92517183038849574863025 : Int) * (46286940968241000564724326098804076181388897783522043179195024110652824849 : Int) = (791894274067312123659219873157144812973991592845237027906757543140625 : Int) * 12891565313637515392085810882570297476834186197601 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP2 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (791894274067312123659219873157144812973991592845237027906757543140625) (46286940968241000564724326098804076181388897783522043179195024110652824849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46286940968241000564724326098804076181388897783522043179195024110652824849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46286940968241000564724326098804076181388897783522043179195024110652824849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791894274067312123659219873157144812973991592845237027906757543140625 : Int) * 46286940968241000564724326098804076181388897783522043179195024110652824849 = (791894274067312123659219873157144812973991592845237027906757543140625 : Int) * 46286940968241000564724326098804076181388897783522043179195024110652824849 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP2 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 2 q11EdgeS000G030082E0LogP2 q11EdgeS000G030082E0LogP3 q11EdgeS000G030082E0LogP2_exact hBridge19
theorem q11EdgeS000G030082E0LogP4_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082E0LogP4 := by
  have hBridge1 : q11EdgeS000G030082E0LogP4 = N3.frac (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625) (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP3 = N3.frac (791894274067312123659219873157144812973991592845237027906757543140625) (46286940968241000564724326098804076181388897783522043179195024110652824849) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (46286940968241000564724326098804076181388897783522043179195024110652824849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791894274067312123659219873157144812973991592845237027906757543140625 : Int) * (92517183038849574863025 : Int) * (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 : Int) = (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625 : Int) * 46286940968241000564724326098804076181388897783522043179195024110652824849 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP3 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625) (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625 : Int) * 166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 = (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625 : Int) * 166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP3 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 3 q11EdgeS000G030082E0LogP3 q11EdgeS000G030082E0LogP4 q11EdgeS000G030082E0LogP3_exact hBridge19
theorem q11EdgeS000G030082E0LogP5_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082E0LogP5 := by
  have hBridge1 : q11EdgeS000G030082E0LogP5 = N3.frac (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625) (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP4 = N3.frac (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625) (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73263827501302425946677553848254413184902896507518433467723595433835926140904332012687890625 : Int) * (92517183038849574863025 : Int) * (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 : Int) = (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625 : Int) * 166192456235781930599640494461588651653780733509721438477059453332004175330871641722420014618155201 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP4 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625) (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625 : Int) * 596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 = (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625 : Int) * 596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP4 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 4 q11EdgeS000G030082E0LogP4 q11EdgeS000G030082E0LogP5 q11EdgeS000G030082E0LogP4_exact hBridge19
theorem q11EdgeS000G030082E0LogP6_exact : (q11EdgeS000G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082E0LogP6 := by
  have hBridge1 : q11EdgeS000G030082E0LogP6 = N3.frac (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625) (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801) := rfl
  have hBridge2 : q11EdgeS000G030082E0LogP5 = N3.frac (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625) (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249) := rfl
  have hBridge3 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hInt4 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge8 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge10 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge9.trans hBridge8
  have hInt11 : (596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6778162939064697830916313913877803610183414619159369484590709667939663246587556736066451330038557655989810556640625 : Int) * (92517183038849574863025 : Int) * (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 : Int) = (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625 : Int) * 596711122660562954824434478024099709299399780763381125389452946434834289364430911035994608299367892176539777762596756987249 * 3590482601773404414902449 := rfl
  have hBridge15 : (q11EdgeS000G030082E0LogP5 * (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625) (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625 : Int) * 2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 = (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625 : Int) * 2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 := rfl
  have hBridge19 : (q11EdgeS000G030082E0LogP5 * (q11EdgeS000G030082E0LogY ^ 2)) = q11EdgeS000G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0LogY ^ 2) 5 q11EdgeS000G030082E0LogP5 q11EdgeS000G030082E0LogP6 q11EdgeS000G030082E0LogP5_exact hBridge19
def q11EdgeS000G030082E0LogPositive : QI := ⟨((1930298719329 : Rat) / 1099511627776), ((1930298719543 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082E0LogPositive_exact : logPos q11EdgeS000G030082E0LogArgument q11EdgeS000G030082E0LogK = q11EdgeS000G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082E0LogArgument q11EdgeS000G030082E0LogK q11EdgeS000G030082E0LogDown q11EdgeS000G030082E0LogUp q11EdgeS000G030082E0LogY q11EdgeS000G030082E0LogH0 q11EdgeS000G030082E0LogP6 q11EdgeS000G030082E0LogPositive
    q11EdgeS000G030082E0LogDown_exact q11EdgeS000G030082E0LogUp_exact q11EdgeS000G030082E0LogY_exact q11EdgeS000G030082E0LogH0_exact q11EdgeS000G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0LogDown = N3.frac (795345253831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082E0LogUp = N3.frac (99418156729) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G030082E0LogY = N3.frac (-304166373945) (1894856881607) := rfl
  have hBridge7 : q11EdgeS000G030082E0LogH0 = N3.frac (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164) (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739) := rfl
  have hBridge8 : q11EdgeS000G030082E0LogP6 = N3.frac (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625) (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795345253831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795345253830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894856881607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894856881606 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304166373945 : Int) * 1 < (0 : Int) * 1894856881607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304166373944 rfl
  have hBridge16 : q11EdgeS000G030082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082E0LogY) = N3.frac (304166373945) (1894856881607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304166373945) (1894856881607))
  have hInt18 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304166373945 : Int) * (6621087749702920107260032474701167800450979797875878376637271280460775286090931936936283887744962532294965174175219824612164 : Int) * (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) = (-2013912252398796960003314547052799157320165860842354939003591807917041147573748760803704882638512676388044516208931970125560789819666980 : Int) * 1894856881607 * 6563822349266192503068779258265096802293397588397192379283982410783177183008740021395940691293046813941937555388564326859739 := rfl
  have hBridge22 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0) = N3.frac (-2013912252398796960003314547052799157320165860842354939003591807917041147573748760803704882638512676388044516208931970125560789819666980) (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2013912252398796960003314547052799157320165860842354939003591807917041147573748760803704882638512676388044516208931970125560789819666980 : Int) * (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) = (-4027824504797593920006629094105598314640331721684709878007183615834082295147497521607409765277025352776089032417863940251121579639333960 : Int) * 1 * 12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) = N3.frac (-4027824504797593920006629094105598314640331721684709878007183615834082295147497521607409765277025352776089032417863940251121579639333960) (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4059694685030082497813257606511914079574681993511806151202673669534398357115799424336485117208538128398157776944816628601510322660339915375055126158459020471207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304166373945 : Int) * (627096541300595246597563211711812666972376807721321873268749510733606541938949698080553984145008857722740877020221477886172407988525390625 : Int) * (4059694685030082497813257606511914079574681993511806151202673669534398357115799424336485117208538128398157776944816628601510322660339915375055126158459020471207 : Int) = (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 1894856881607 * 2142480904197427134849357171930049463304633596380777825193195437773080407325781359151491416624611470330364551925378550836740235212750399063471872801 := rfl
  have hBridge32 : ((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) = N3.frac (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625) (4059694685030082497813257606511914079574681993511806151202673669534398357115799424336485117208538128398157776944816628601510322660339915375055126158459020471207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894856881607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304166373945 : Int) * (-304166373945 : Int) * (3590482601773404414902449 : Int) = (92517183038849574863025 : Int) * 1894856881607 * 1894856881607 := rfl
  have hBridge37 : (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) = N3.frac (92517183038849574863025) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082E0LogY ^ 2) = (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogY) := pow_two q11EdgeS000G030082E0LogY
  have hBridge39 : (q11EdgeS000G030082E0LogY ^ 2) = N3.frac (92517183038849574863025) (3590482601773404414902449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590482601773404414902449 - (92517183038849574863025 : Int) * 1) * (3590482601773404414902449 : Int) = (3497965418734554840039424 : Int) * 1 * 3590482601773404414902449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2)) = N3.frac (3497965418734554840039424) (3590482601773404414902449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4059694685030082497813257606511914079574681993511806151202673669534398357115799424336485117208538128398157776944816628601510322660339915375055126158459020471207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590482601773404414902449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3955087155092112192618532391755951052625930254736205800300544492060362166392475311696014238661731669663409439703242854399791642863993671170425415390607947333632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3497965418734554840039424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 3590482601773404414902449 * (3955087155092112192618532391755951052625930254736205800300544492060362166392475311696014238661731669663409439703242854399791642863993671170425415390607947333632 : Int) = (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 4059694685030082497813257606511914079574681993511806151202673669534398357115799424336485117208538128398157776944816628601510322660339915375055126158459020471207 * (3497965418734554840039424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))) = N3.frac (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625) (3955087155092112192618532391755951052625930254736205800300544492060362166392475311696014238661731669663409439703242854399791642863993671170425415390607947333632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3955087155092112192618532391755951052625930254736205800300544492060362166392475311696014238661731669663409439703242854399791642863993671170425415390607947333632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * (1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 : Int) = (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 1 * 3955087155092112192618532391755951052625930254736205800300544492060362166392475311696014238661731669663409439703242854399791642863993671170425415390607947333632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2)))) = N3.frac (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625) (1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G030082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G030082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99418156729 : Int) * 1099511627776 - (795345253831 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795345253831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795345253831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795345253831 : Int) = (1 : Int) * 1099511627776 * (795345253831 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) / q11EdgeS000G030082E0LogDown) = N3.frac (1) (795345253831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4027824504797593920006629094105598314640331721684709878007183615834082295147497521607409765277025352776089032417863940251121579639333960 : Int) * 1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 - (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573) * (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) = (-7044595417354966795198740739457839468909108332108401608889670513020824682908771812629396296637638070195995603036474565515241834603355284905754967498714170941395 : Int) * 12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 * 1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) = N3.frac (-7044595417354966795198740739457839468909108332108401608889670513020824682908771812629396296637638070195995603036474565515241834603355284905754967498714170941395) (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7044595417354966795198740739457839468909108332108401608889670513020824682908771812629396296637638070195995603036474565515241834603355284905754967498714170941395 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) * (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Int) = (18210150482459427297914974306659088328062792944142848683024047242640025873289774446323953095275261906930887235318631266640353310757393291943531835531850159918653633863111434513 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogK : Rat) * L2.lo)) = N3.frac (18210150482459427297914974306659088328062792944142848683024047242640025873289774446323953095275261906930887235318631266640353310757393291943531835531850159918653633863111434513) (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4027824504797593920006629094105598314640331721684709878007183615834082295147497521607409765277025352776089032417863940251121579639333960 : Int) * 1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 + (190741681080852990427683900779310415236107715082808952254370363164333958713900899226914631874210365323432502730069943369446064792978919233970947265625 : Int) * 12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573) * (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) = (-7044595413158649811419974950048793651764279196914031877067873563424676693293424720923576513645516168963367565920959505453703080475541859460218744351353331097645 : Int) * 12437503948152870331115068843156443807723654760235318077124111698380849207611695862768490637351862542467886527363095839582168112417920573 * 1977543577546056096309266195877975526312965127368102900150272246030181083196237655848007119330865834831704719851621427199895821431996835585212707695303973666816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) = N3.frac (-7044595413158649811419974950048793651764279196914031877067873563424676693293424720923576513645516168963367565920959505453703080475541859460218744351353331097645) (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795345253831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7044595413158649811419974950048793651764279196914031877067873563424676693293424720923576513645516168963367565920959505453703080475541859460218744351353331097645 : Int) * 795345253831 + (1 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) * (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) = (-7044595413131299450996966971716291680874476711376324454654661192273108992568895178011883842670699313254332841740690969765888165532402493394242925934528713826349 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 * 795345253831 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) / q11EdgeS000G030082E0LogDown)) = N3.frac (-7044595413131299450996966971716291680874476711376324454654661192273108992568895178011883842670699313254332841740690969765888165532402493394242925934528713826349) (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7044595413131299450996966971716291680874476711376324454654661192273108992568895178011883842670699313254332841740690969765888165532402493394242925934528713826349 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976) * (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Int) = (18210150484473428831550606204490322134297551991267735361053745218728961289532772387692298560798225716699872504976577933500361514657757356450591220674863805419484293421381426927 : Int) * 21752979353006617059401928154657730789442616401049131901652994706331991915158614214328078312639524183148751918367835699198854035751965191437339784648343710334976 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) / q11EdgeS000G030082E0LogDown)) + ((q11EdgeS000G030082E0LogK : Rat) * L2.hi)) = N3.frac (18210150484473428831550606204490322134297551991267735361053745218728961289532772387692298560798225716699872504976577933500361514657757356450591220674863805419484293421381426927) (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930298719329 : Int) * 10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 ≤ (18210150482459427297914974306659088328062792944142848683024047242640025873289774446323953095275261906930887235318631266640353310757393291943531835531850159918653633863111434513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4575094569301435834659193971250310958373784885159893584429687922735805830293201195839978967970634328725850917830790034609360893744034026355289543131951563167168521467055833088 rfl
  have hInt115 : (18210150482459427297914974306659088328062792944142848683024047242640025873289774446323953095275261906930887235318631266640353310757393291943531835531850159918653633863111434513 : Int) * 1099511627776 < ((1930298719329 : Int)+1) * 10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5797534287837492130219807719927882510407980290206094146384766492743850348733695383105218286515222768493974787872866972226030167920530674456735424370806324832831478532944166911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogK : Rat) * L2.lo))) = N3.frac (1930298719329) 1099511627776 := root129_rdn_cert (1930298719329 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930298719543 : Int)-1) * 10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 < (18210150484473428831550606204490322134297551991267735361053745218728961289532772387692298560798225716699872504976577933500361514657757356450591220674863805419484293421381426927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9623252589783822574199840177915199603284646652174945080149003081843816573690761477575389349518476982278218015993062565874469444364084355086615383842658670208301003079367524351 rfl
  have hInt119 : (18210150484473428831550606204490322134297551991267735361053745218728961289532772387692298560798225716699872504976577933500361514657757356450591220674863805419484293421381426927 : Int) * 1099511627776 ≤ (1930298719543 : Int) * 10372628857138927964879001691178193468781765175365987730814454415479656179026896578945197254485857097219825705703657006835391061664564700812024967502757888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749376267355105390679161513262993865497118523191042650665451333635839605336135101369807904967380114941607689710594440960921617300480345725409583660099217791698996920632475648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) / q11EdgeS000G030082E0LogDown)) + ((q11EdgeS000G030082E0LogK : Rat) * L2.hi))) = N3.frac (1930298719543) 1099511627776 := root129_rup_cert (1930298719543 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082E0LogPositive.lo = N3.frac (1930298719329) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082E0LogPositive.hi = N3.frac (1930298719543) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930298719329 : Int) * 1099511627776 = (1930298719329 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogK : Rat) * L2.lo))) = q11EdgeS000G030082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930298719543 : Int) * 1099511627776 = (1930298719543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082E0LogY * q11EdgeS000G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E0LogY) * q11EdgeS000G030082E0LogP6) / ((1 : Rat) - (q11EdgeS000G030082E0LogY ^ 2))))) + ((q11EdgeS000G030082E0LogUp - q11EdgeS000G030082E0LogDown) / q11EdgeS000G030082E0LogDown)) + ((q11EdgeS000G030082E0LogK : Rat) * L2.hi))) = q11EdgeS000G030082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082E0LogValue : QI := ⟨((1930298719329 : Rat) / 1099511627776), ((1930298719543 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082E0LogValue_exact : logI q11EdgeS000G030082E0LogArgument = q11EdgeS000G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082E0LogArgument q11EdgeS000G030082E0LogK q11EdgeS000G030082E0LogPositive q11EdgeS000G030082E0LogValue q11EdgeS000G030082E0LogK_exact q11EdgeS000G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0LogArgument = N3.frac (370767108501701333665180832928083280401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (370767108501701333665180832928083280401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370767108501701333665180832928083280400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082E0LogPositive.lo = N3.frac (1930298719329) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082E0LogPositive.hi = N3.frac (1930298719543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082E0LogValue.lo = N3.frac (1930298719329) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082E0LogValue.hi = N3.frac (1930298719543) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930298719329 : Int) * 1099511627776 = (1930298719329 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082E0LogPositive.lo = q11EdgeS000G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930298719543 : Int) * 1099511627776 = (1930298719543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082E0LogPositive.hi = q11EdgeS000G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082E0AtanMagnitude : Rat := ((19250542193889411049 : Rat) / 428641742000000000)
def q11EdgeS000G030082E0AtanReduced : Rat := ((428641742000000000 : Rat) / 19250542193889411049)
def q11EdgeS000G030082E0AtanRatio : Rat := ((428641742000000000 : Rat) / 19250542193889411049)
def q11EdgeS000G030082E0AtanDown : Rat := ((6120562407 : Rat) / 274877906944)
def q11EdgeS000G030082E0AtanUp : Rat := ((24482249629 : Rat) / 1099511627776)
def q11EdgeS000G030082E0AtanIndex : Nat := 0
theorem q11EdgeS000G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082E0AtanArgument = q11EdgeS000G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082E0AtanArgument = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (19250542193889411049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250542193889411049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082E0AtanMagnitude = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19250542193889411049 : Int) * 428641742000000000 = (19250542193889411049 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082E0AtanArgument = q11EdgeS000G030082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082E0AtanMagnitude = q11EdgeS000G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G030082E0AtanMagnitude = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (19250542193889411049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18821900451889411048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (19250542193889411049 : Int) = (428641742000000000 : Int) * 1 * (19250542193889411049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082E0AtanMagnitude) = N3.frac (428641742000000000) (19250542193889411049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082E0AtanReduced = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hInt14 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 19250542193889411049 = (428641742000000000 : Int) * 19250542193889411049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082E0AtanMagnitude) = q11EdgeS000G030082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082E0AtanIndex_exact : atIdx q11EdgeS000G030082E0AtanReduced = q11EdgeS000G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G030082E0AtanReduced = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19250542193889411049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19250542193889411048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 19250542193889411049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15821408257889411048 rfl
  have hBridge13 : q11EdgeS000G030082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082E0AtanIndex]
theorem q11EdgeS000G030082E0AtanRatio_exact : (q11EdgeS000G030082E0AtanReduced - (q11EdgeS000G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082E0AtanReduced * ((q11EdgeS000G030082E0AtanIndex : Rat) / 4)) = q11EdgeS000G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G030082E0AtanReduced = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 19250542193889411049) * (19250542193889411049 : Int) = (428641742000000000 : Int) * 19250542193889411049 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082E0AtanReduced - ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (19250542193889411049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19250542193889411049 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082E0AtanReduced * ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082E0AtanReduced * ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (19250542193889411049 : Int) = (428641742000000000 : Int) * 19250542193889411049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082E0AtanReduced - ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082E0AtanReduced * ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (19250542193889411049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082E0AtanRatio = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hInt35 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19250542193889411049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 19250542193889411049 = (428641742000000000 : Int) * 19250542193889411049 := rfl
  have hBridge38 : ((q11EdgeS000G030082E0AtanReduced - ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082E0AtanReduced * ((q11EdgeS000G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082E0AtanDown_exact : rdn q11EdgeS000G030082E0AtanRatio = q11EdgeS000G030082E0AtanDown := by
  have hBridge1 : q11EdgeS000G030082E0AtanRatio = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hInt2 : 0 < (19250542193889411049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24482249628 : Int) * 19250542193889411049 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14012888264480660228 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((24482249628 : Int)+1) * 19250542193889411049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5237653929408750820 rfl
  have hBridge5 : (rdn q11EdgeS000G030082E0AtanRatio) = N3.frac (24482249628) 1099511627776 := root129_rdn_cert (24482249628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24482249628 : Int) * 274877906944 = (6120562407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082E0AtanRatio) = q11EdgeS000G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082E0AtanUp_exact : rup q11EdgeS000G030082E0AtanRatio = q11EdgeS000G030082E0AtanUp := by
  have hBridge1 : q11EdgeS000G030082E0AtanRatio = N3.frac (428641742000000000) (19250542193889411049) := rfl
  have hInt2 : 0 < (19250542193889411049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24482249629 : Int)-1) * 19250542193889411049 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14012888264480660227 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (24482249629 : Int) * 19250542193889411049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5237653929408750821 rfl
  have hBridge5 : (rup q11EdgeS000G030082E0AtanRatio) = N3.frac (24482249629) 1099511627776 := root129_rup_cert (24482249629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082E0AtanUp = N3.frac (24482249629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24482249629 : Int) * 1099511627776 = (24482249629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082E0AtanRatio) = q11EdgeS000G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082E0AtanH0 : Rat := ((947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G030082E0AtanH1 : Rat := ((12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G030082E0AtanH2 : Rat := ((33202896191076949794774308218751749977405689260022512679781686749844717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G030082E0AtanH3 : Rat := ((62774691848654847069703220708584433671410431271 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G030082E0AtanH4 : Rat := ((830799349427455722907655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082E0AtanP1 : Rat := ((37461284177981633649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G030082E0AtanP2 : Rat := ((1403347812263497081495752548366849055201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G030082E0AtanP3 : Rat := ((52571211195751683207490898022451995655003019883266160058449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G030082E0AtanP4 : Rat := ((1969385082184743449640330764044862849932903816062367748391155033597866345150401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G030082E0AtanP5 : Rat := ((73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G030082E0AtanP6 : Rat := ((2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G030082E0AtanH6_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 6 0 = q11EdgeS000G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082E0AtanH5_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 5 1 = q11EdgeS000G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37461284177981633649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH6)) = q11EdgeS000G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 5 0 q11EdgeS000G030082E0AtanH6 q11EdgeS000G030082E0AtanH5 q11EdgeS000G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dacdb2c0eaa05632 : q11EdgeS000G030082E0AtanH4 = N3.frac (830799349427455722907655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanH4_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 4 2 = q11EdgeS000G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH4 = N3.frac (830799349427455722907655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dacdb2c0eaa05632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37461284177981633649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-37461284177981633649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH5) = N3.frac (-37461284177981633649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-37461284177981633649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830799349427455722907655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH5)) = N3.frac (830799349427455722907655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830799349427455722907655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830799349427455722907655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH5)) = q11EdgeS000G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 4 1 q11EdgeS000G030082E0AtanH5 q11EdgeS000G030082E0AtanH4 q11EdgeS000G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d99377f2afffad9 : q11EdgeS000G030082E0AtanH3 = N3.frac (62774691848654847069703220708584433671410431271) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanH3_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 3 3 = q11EdgeS000G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH3 = N3.frac (62774691848654847069703220708584433671410431271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d99377f2afffad9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH4 = N3.frac (830799349427455722907655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dacdb2c0eaa05632
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37461284177981633649 : Int) * (830799349427455722907655 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-3458090058198242408765992456193189918631455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH4) = N3.frac (-3458090058198242408765992456193189918631455) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-3458090058198242408765992456193189918631455 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62774691848654847069703220708584433671410431271 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH4)) = N3.frac (62774691848654847069703220708584433671410431271) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62774691848654847069703220708584433671410431271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62774691848654847069703220708584433671410431271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH4)) = q11EdgeS000G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 3 2 q11EdgeS000G030082E0AtanH4 q11EdgeS000G030082E0AtanH3 q11EdgeS000G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b2a59666370316c : q11EdgeS000G030082E0AtanH2 = N3.frac (33202896191076949794774308218751749977405689260022512679781686749844717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanH2_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 2 4 = q11EdgeS000G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH2 = N3.frac (33202896191076949794774308218751749977405689260022512679781686749844717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b2a59666370316c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH3 = N3.frac (62774691848654847069703220708584433671410431271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d99377f2afffad9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-37461284177981633649 : Int) * (62774691848654847069703220708584433671410431271 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-2351620570527686451090873691287002503054533709494523387592215437879 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH3) = N3.frac (-2351620570527686451090873691287002503054533709494523387592215437879) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-2351620570527686451090873691287002503054533709494523387592215437879 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33202896191076949794774308218751749977405689260022512679781686749844717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH3)) = N3.frac (33202896191076949794774308218751749977405689260022512679781686749844717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33202896191076949794774308218751749977405689260022512679781686749844717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33202896191076949794774308218751749977405689260022512679781686749844717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH3)) = q11EdgeS000G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 2 3 q11EdgeS000G030082E0AtanH3 q11EdgeS000G030082E0AtanH2 q11EdgeS000G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1365888d93918c91 : q11EdgeS000G030082E0AtanH1 = N3.frac (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanH1_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 1 5 = q11EdgeS000G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH1 = N3.frac (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1365888d93918c91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH2 = N3.frac (33202896191076949794774308218751749977405689260022512679781686749844717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b2a59666370316c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-37461284177981633649 : Int) * (33202896191076949794774308218751749977405689260022512679781686749844717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1243823129745957588081817257228080091427871825141716607216563578600331319846767928732082333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH2) = N3.frac (-1243823129745957588081817257228080091427871825141716607216563578600331319846767928732082333) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1243823129745957588081817257228080091427871825141716607216563578600331319846767928732082333 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH2)) = N3.frac (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH2)) = q11EdgeS000G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 1 4 q11EdgeS000G030082E0AtanH2 q11EdgeS000G030082E0AtanH1 q11EdgeS000G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3720100f83b056fc : q11EdgeS000G030082E0AtanH0 = N3.frac (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanH0_exact : hsum (-q11EdgeS000G030082E0AtanDown ^ 2) 0 6 = q11EdgeS000G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge8 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (-37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E0AtanH0 = N3.frac (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3720100f83b056fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E0AtanH1 = N3.frac (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1365888d93918c91
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-37461284177981633649 : Int) * (12544410144831196418649379988830085231802761689506742154096975477287187812582613806303531589161 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-156643237760225730612984117371965143721905676490365420865879943827227962008653750293598010028298716306983960426163 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH1) = N3.frac (-156643237760225730612984117371965143721905676490365420865879943827227962008653750293598010028298716306983960426163) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-156643237760225730612984117371965143721905676490365420865879943827227962008653750293598010028298716306983960426163 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH1)) = N3.frac (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082E0AtanDown ^ 2)) * q11EdgeS000G030082E0AtanH1)) = q11EdgeS000G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E0AtanDown ^ 2) 0 5 q11EdgeS000G030082E0AtanH1 q11EdgeS000G030082E0AtanH0 q11EdgeS000G030082E0AtanH1_exact hBridge33
theorem q11EdgeS000G030082E0AtanP0_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78a4e5f471d8e2f5 : q11EdgeS000G030082E0AtanP1 = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP1_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP1 = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_78a4e5f471d8e2f5
  have hBridge2 : q11EdgeS000G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP0 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37461284177981633649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (37461284177981633649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP0 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 0 q11EdgeS000G030082E0AtanP0 q11EdgeS000G030082E0AtanP1 q11EdgeS000G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6260f80362af8ee : q11EdgeS000G030082E0AtanP2 = N3.frac (1403347812263497081495752548366849055201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP2_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP2 = N3.frac (1403347812263497081495752548366849055201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c6260f80362af8ee
  have hBridge2 : q11EdgeS000G030082E0AtanP1 = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_78a4e5f471d8e2f5
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37461284177981633649 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1403347812263497081495752548366849055201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP1 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (1403347812263497081495752548366849055201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1403347812263497081495752548366849055201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1403347812263497081495752548366849055201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP1 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 1 q11EdgeS000G030082E0AtanP1 q11EdgeS000G030082E0AtanP2 q11EdgeS000G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d48be69e9305ff49 : q11EdgeS000G030082E0AtanP3 = N3.frac (52571211195751683207490898022451995655003019883266160058449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP3_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP3 = N3.frac (52571211195751683207490898022451995655003019883266160058449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d48be69e9305ff49
  have hBridge2 : q11EdgeS000G030082E0AtanP2 = N3.frac (1403347812263497081495752548366849055201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c6260f80362af8ee
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1403347812263497081495752548366849055201 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (52571211195751683207490898022451995655003019883266160058449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP2 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (52571211195751683207490898022451995655003019883266160058449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52571211195751683207490898022451995655003019883266160058449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (52571211195751683207490898022451995655003019883266160058449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP2 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 2 q11EdgeS000G030082E0AtanP2 q11EdgeS000G030082E0AtanP3 q11EdgeS000G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_638c88f831d3f448 : q11EdgeS000G030082E0AtanP4 = N3.frac (1969385082184743449640330764044862849932903816062367748391155033597866345150401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP4_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP4 = N3.frac (1969385082184743449640330764044862849932903816062367748391155033597866345150401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_638c88f831d3f448
  have hBridge2 : q11EdgeS000G030082E0AtanP3 = N3.frac (52571211195751683207490898022451995655003019883266160058449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d48be69e9305ff49
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52571211195751683207490898022451995655003019883266160058449 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1969385082184743449640330764044862849932903816062367748391155033597866345150401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP3 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (1969385082184743449640330764044862849932903816062367748391155033597866345150401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1969385082184743449640330764044862849932903816062367748391155033597866345150401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1969385082184743449640330764044862849932903816062367748391155033597866345150401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP3 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 3 q11EdgeS000G030082E0AtanP3 q11EdgeS000G030082E0AtanP4 q11EdgeS000G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1711223b3015ef3 : q11EdgeS000G030082E0AtanP5 = N3.frac (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP5_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP5 = N3.frac (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1711223b3015ef3
  have hBridge2 : q11EdgeS000G030082E0AtanP4 = N3.frac (1969385082184743449640330764044862849932903816062367748391155033597866345150401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_638c88f831d3f448
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1969385082184743449640330764044862849932903816062367748391155033597866345150401 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP4 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP4 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 4 q11EdgeS000G030082E0AtanP4 q11EdgeS000G030082E0AtanP5 q11EdgeS000G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7788fae8e413ab60 : q11EdgeS000G030082E0AtanP6 = N3.frac (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanP6_exact : (q11EdgeS000G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G030082E0AtanP6 = N3.frac (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7788fae8e413ab60
  have hBridge2 : q11EdgeS000G030082E0AtanP5 = N3.frac (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b1711223b3015ef3
  have hBridge3 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6120562407 : Int) * (6120562407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37461284177981633649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E0AtanDown ^ 2) = (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanDown) := pow_two q11EdgeS000G030082E0AtanDown
  have hBridge10 : (q11EdgeS000G030082E0AtanDown ^ 2) = N3.frac (37461284177981633649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73775694219600389045326893796759426823802931955404271156088020131306777291498928805509258587443249 : Int) * (37461284177981633649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E0AtanP5 * (q11EdgeS000G030082E0AtanDown ^ 2)) = N3.frac (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E0AtanP5 * (q11EdgeS000G030082E0AtanDown ^ 2)) = q11EdgeS000G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E0AtanDown ^ 2) 5 q11EdgeS000G030082E0AtanP5 q11EdgeS000G030082E0AtanP6 q11EdgeS000G030082E0AtanP5_exact hBridge19
def q11EdgeS000G030082E0AtanSeries : QI := ⟨((5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Rat) / (5005 * 2 ^ 494)), ((5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G030082E0AtanShifted : QI := ⟨((5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Rat) / (5005 * 2 ^ 494)), ((5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G030082E0AtanPositive : QI := ⟨((7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G030082E0AtanValue : QI := ⟨((1702630621413 : Rat) / 1099511627776), ((1702630621415 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4486ba98cac8ab24 : q11EdgeS000G030082E0AtanSeries.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3a2c89e17a501a3 : q11EdgeS000G030082E0AtanSeries.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanSeries_exact : atser q11EdgeS000G030082E0AtanRatio = q11EdgeS000G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082E0AtanRatio q11EdgeS000G030082E0AtanDown q11EdgeS000G030082E0AtanUp q11EdgeS000G030082E0AtanH0 q11EdgeS000G030082E0AtanP6 q11EdgeS000G030082E0AtanSeries
    q11EdgeS000G030082E0AtanDown_exact q11EdgeS000G030082E0AtanUp_exact q11EdgeS000G030082E0AtanH0_exact q11EdgeS000G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0AtanDown = N3.frac (6120562407) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082E0AtanUp = N3.frac (24482249629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082E0AtanH0 = N3.frac (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3720100f83b056fc
  have hBridge7 : q11EdgeS000G030082E0AtanP6 = N3.frac (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7788fae8e413ab60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6120562407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6120562407 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6120562407 : Int) * (947954130862981930314851418292333742041009320519084445026639930095835452164642976586862183748139983890602502056331597 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (5802012416920325670605373264590690037833837099505721980288510469669678375776760577074129851938791941574407274666123368924473979 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) = N3.frac (5802012416920325670605373264590690037833837099505721980288510469669678375776760577074129851938791941574407274666123368924473979) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6120562407 : Int) * (2763732246588327121331043039601487235105666562355391844850059845729316170249571869205357929311732419459647575096285601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) = N3.frac (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat)) = N3.frac (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5802012416920325670605373264590690037833837099505721980288510469669678375776760577074129851938791941574407274666123368924473979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) - ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat))) = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5802012416920325670605373264590690037833837099505721980288510469669678375776760577074129851938791941574407274666123368924473979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (16915595691482168983837309830283875032478113434229332699343652843471072049446741390503034705124752830587874201603035054816001607 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (5699039625938473971437178463248096050894814482636888665830506125025140307297748799745082836242576807944274998776781024904038471050864231903688215226567 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) + ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat))) = N3.frac (5699039625938473971437178463248096050894814482636888665830506125025140307297748799745082836242576807944274998776781024904038471050864231903688215226567) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24482249629 : Int) * 274877906944 - (6120562407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G030082E0AtanUp - q11EdgeS000G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((5699039625938473971437178463248096050894814482636888665830506125025140307297748799745082836242576807944274998776781024904038471050864231903688215226567 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) + ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G030082E0AtanUp - q11EdgeS000G030082E0AtanDown)) = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082E0AtanSeries.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4486ba98cac8ab24
  have hBridge52 : q11EdgeS000G030082E0AtanSeries.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3a2c89e17a501a3
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) - ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat))) = q11EdgeS000G030082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanH0) + ((q11EdgeS000G030082E0AtanDown * q11EdgeS000G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G030082E0AtanUp - q11EdgeS000G030082E0AtanDown)) = q11EdgeS000G030082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b06d2c22a7da87a7 : q11EdgeS000G030082E0AtanShifted.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb053ad501efbae2 : q11EdgeS000G030082E0AtanShifted.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanShifted_exact : atanS q11EdgeS000G030082E0AtanReduced = q11EdgeS000G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082E0AtanReduced q11EdgeS000G030082E0AtanRatio q11EdgeS000G030082E0AtanIndex q11EdgeS000G030082E0AtanSeries q11EdgeS000G030082E0AtanShifted
    q11EdgeS000G030082E0AtanIndex_exact q11EdgeS000G030082E0AtanRatio_exact q11EdgeS000G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0AtanSeries.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4486ba98cac8ab24
  have hBridge5 : q11EdgeS000G030082E0AtanSeries.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3a2c89e17a501a3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082E0AtanSeries.lo) = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082E0AtanSeries.hi) = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082E0AtanShifted.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b06d2c22a7da87a7
  have hBridge17 : q11EdgeS000G030082E0AtanShifted.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb053ad501efbae2
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082E0AtanSeries.lo) = q11EdgeS000G030082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082E0AtanSeries.hi) = q11EdgeS000G030082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_99feac71b2904879 : q11EdgeS000G030082E0AtanPositive.lo = N3.frac (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08c1074be079c689 : q11EdgeS000G030082E0AtanPositive.hi = N3.frac (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E0AtanPositive_exact : atanP q11EdgeS000G030082E0AtanMagnitude = q11EdgeS000G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082E0AtanMagnitude q11EdgeS000G030082E0AtanReduced q11EdgeS000G030082E0AtanShifted q11EdgeS000G030082E0AtanPositive
    q11EdgeS000G030082E0AtanReduced_exact q11EdgeS000G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0AtanMagnitude = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (19250542193889411049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18821900451889411048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082E0AtanShifted.lo = N3.frac (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b06d2c22a7da87a7
  have hBridge24 : q11EdgeS000G030082E0AtanShifted.hi = N3.frac (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb053ad501efbae2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (5699039626171294951603547262428855453037500095081047066485867846094507247899291176513566459042422325308907744097204475824957653166534035497366061836487 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082E0AtanShifted.hi) = N3.frac (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (5699039625938473971424153454565654780777259754067570082055497977680783721119254187055610110764502817073587662053834965224485807915629894911479893989177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082E0AtanShifted.lo) = N3.frac (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082E0AtanPositive.lo = N3.frac (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99feac71b2904879
  have hBridge46 : q11EdgeS000G030082E0AtanPositive.hi = N3.frac (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08c1074be079c689
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082E0AtanShifted.hi) = q11EdgeS000G030082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082E0AtanShifted.lo) = q11EdgeS000G030082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082E0AtanValue_exact : atanI q11EdgeS000G030082E0AtanArgument = q11EdgeS000G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082E0AtanArgument q11EdgeS000G030082E0AtanMagnitude q11EdgeS000G030082E0AtanPositive q11EdgeS000G030082E0AtanValue
    q11EdgeS000G030082E0AtanMagnitude_exact q11EdgeS000G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0AtanArgument = N3.frac (19250542193889411049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (19250542193889411049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250542193889411049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082E0AtanPositive.lo = N3.frac (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99feac71b2904879
  have hBridge10 : q11EdgeS000G030082E0AtanPositive.hi = N3.frac (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08c1074be079c689
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702630621413 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2508847842458010103596794054551931964560958280150542266467299583485083213988260218466376453214354629947901213863319001043754878187700307134745056045709442032894738432 rfl
  have hInt13 : (7560885050559385068138640557908182800754730174427316667920416043446320141920017693056472314615727737727722770617357266148829345781716947741791767152426406060154212757 : Int) * 1099511627776 < ((1702630621413 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2373761999520596495798485362671442210523958502361389174173350598678974771259529446753039811108388281194265595593756045078656721273186526602124422354290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G030082E0AtanPositive.lo) = N3.frac (1702630621413) 1099511627776 := root129_rdn_cert (1702630621413 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702630621415 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2508847869573595809425864192994831352255098293373491501488392159861676564228762858491555761796143870710039625589695047126929554915752233520611221878469607343075098623 rfl
  have hInt17 : (7560885050563825775945405936522204874894365574599780679764742640535105910092383636789900719705348634681965452869058442378285751828569433808163677899504056476397153899 : Int) * 1099511627776 ≤ (1702630621415 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2373761972405010789969415224228542822829818489138439939152258022302381421019026806727860502526599040432127183867379998995482044545134600216258256521530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G030082E0AtanPositive.hi) = N3.frac (1702630621415) 1099511627776 := root129_rup_cert (1702630621415 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082E0AtanValue.lo = N3.frac (1702630621413) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082E0AtanValue.hi = N3.frac (1702630621415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702630621413 : Int) * 1099511627776 = (1702630621413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082E0AtanPositive.lo) = q11EdgeS000G030082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702630621415 : Int) * 1099511627776 = (1702630621415 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082E0AtanPositive.hi) = q11EdgeS000G030082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082E0 : EV := ⟨⟨((-115982003849 : Rat) / 549755813888), ((-14497750465 : Rat) / 68719476736)⟩, ⟨((1930298719329 : Rat) / 2199023255552), ((1930298719543 : Rat) / 2199023255552)⟩, ⟨((1702630621413 : Rat) / 1099511627776), ((1702630621415 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082E0AtU_exact : edge q11EdgeS000G030082E0U q11EdgeS000G030082Y = q11EdgeS000G030082E0 := by
  refine q11Edge082_exact q11EdgeS000G030082E0U q11EdgeS000G030082Y q11EdgeS000G030082E0LogArgument q11EdgeS000G030082E0AtanArgument q11EdgeS000G030082E0LogValue q11EdgeS000G030082E0AtanValue q11EdgeS000G030082E0
    q11EdgeS000G030082E0LogArgument_exact q11EdgeS000G030082E0AtanArgument_exact q11EdgeS000G030082E0LogValue_exact q11EdgeS000G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E0U = N3.frac (19250542193889411049) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (19250542193889411049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250542193889411049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082E0LogValue.lo = N3.frac (1930298719329) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082E0LogValue.hi = N3.frac (1930298719543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930298719329 : Int) * (2199023255552 : Int) = (1930298719329 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) = N3.frac (1930298719329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930298719543 : Int) * (2199023255552 : Int) = (1930298719543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) = N3.frac (1930298719543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082E0AtanValue.lo = N3.frac (1702630621413) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082E0AtanValue.hi = N3.frac (1702630621415) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930298719329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268724536223 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268724536223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19250542193889411049 : Int) * (-268724536223 : Int) * (17601816743050016737470709760000 : Int) = (-5173093023094224928693136927927 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (-5173093023094224928693136927927) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1702630621413 : Int) * (13751419330507825576148992 : Int) = (1140341493039079408509375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.lo) = N3.frac (1140341493039079408509375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5173093023094224928693136927927 : Int) * 13751419330507825576148992 + (1140341493039079408509375 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-3713455912004203285801136927927 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.lo)) = N3.frac (-3713455912004203285801136927927) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930298719543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268724536009 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268724536009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19250542193889411049 : Int) * (-268724536009 : Int) * (17601816743050016737470709760000 : Int) = (-5173093018974608899200802963441 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5173093018974608899200802963441) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1702630621415 : Int) * (13751419330507825576148992 : Int) = (1140341493040418913953125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.hi) = N3.frac (1140341493040418913953125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5173093018974608899200802963441 : Int) * 13751419330507825576148992 + (1140341493040418913953125 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-3713455907882872689340802963441 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.hi)) = N3.frac (-3713455907882872689340802963441) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-231964007698 : Int) * 17601816743050016737470709760000 ≤ (-3713455912004203285801136927927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1487197164468751961683969179648 rfl
  have hInt80 : (-3713455912004203285801136927927 : Int) * 1099511627776 < ((-231964007698 : Int)+1) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16114619578581264775786740580351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.lo))) = N3.frac (-231964007698) 1099511627776 := root129_rdn_cert (-231964007698 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-231964007440 : Int)-1) * 17601816743050016737470709760000 < (-3713455907882872689340802963441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9271206917749231540292796022783 rfl
  have hInt84 : (-3713455907882872689340802963441 : Int) * 1099511627776 ≤ (-231964007440 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8330609825300785197177913737216 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.hi))) = N3.frac (-231964007440) 1099511627776 := root129_rup_cert (-231964007440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082E0.g.lo = N3.frac (-115982003849) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-231964007698 : Int) * 549755813888 = (-115982003849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.lo))) = q11EdgeS000G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082E0.g.hi = N3.frac (-14497750465) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-231964007440 : Int) * 68719476736 = (-14497750465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E0AtanValue.hi))) = q11EdgeS000G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082E0.l.lo = N3.frac (1930298719329) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930298719329 : Int) * 2199023255552 = (1930298719329 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.lo) = q11EdgeS000G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082E0.l.hi = N3.frac (1930298719543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930298719543 : Int) * 2199023255552 = (1930298719543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E0LogValue.hi) = q11EdgeS000G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082E0.a.lo = N3.frac (1702630621413) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702630621413 : Int) * 1099511627776 = (1702630621413 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082E0AtanValue.lo = q11EdgeS000G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082E0.a.hi = N3.frac (1702630621415) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702630621415 : Int) * 1099511627776 = (1702630621415 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082E0AtanValue.hi = q11EdgeS000G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082E0_exact : edge (q11EdgeS000G030082X) q11EdgeS000G030082Y = q11EdgeS000G030082E0 := by
  rw [q11EdgeS000G030082E0U_exact]
  exact q11EdgeS000G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
