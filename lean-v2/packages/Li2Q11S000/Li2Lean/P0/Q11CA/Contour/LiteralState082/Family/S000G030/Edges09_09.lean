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
def q11EdgeS000G030082F00U : Rat := ((23252731961234913549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082F00LogArgument : Rat := ((540873277404020463662863663553503775401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082F00AtanArgument : Rat := ((23252731961234913549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082F00U_exact : q11EdgeS000G030082X + frequencyEdge 0 = q11EdgeS000G030082F00U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 2 + (1 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (23252731961234913549 : Int) * 8004379534691005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G030082X + frequencyEdge 0) = N3.frac (23252731961234913549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082F00U = N3.frac (23252731961234913549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23252731961234913549 : Int) * 8004379534691005000 = (23252731961234913549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X + frequencyEdge 0) = q11EdgeS000G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082F00LogArgument_exact : q11EdgeS000G030082F00U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082F00LogArgument := by
  have hBridge1 : q11EdgeS000G030082F00U = N3.frac (23252731961234913549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23252731961234913549 : Int) * (23252731961234913549 : Int) * (64070091735380189716260827910025000000 : Int) = (540689543661035669098863663553503775401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082F00U * q11EdgeS000G030082F00U) = N3.frac (540689543661035669098863663553503775401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00U ^ 2) = (q11EdgeS000G030082F00U * q11EdgeS000G030082F00U) := pow_two q11EdgeS000G030082F00U
  have hBridge8 : (q11EdgeS000G030082F00U ^ 2) = N3.frac (540689543661035669098863663553503775401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((540689543661035669098863663553503775401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082F00U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082F00LogArgument = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 = (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082F00U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082F00AtanArgument_exact : q11EdgeS000G030082F00U / q11EdgeS000G030082Y = q11EdgeS000G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G030082F00U = N3.frac (23252731961234913549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23252731961234913549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (23252731961234913549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082F00U / q11EdgeS000G030082Y) = N3.frac (23252731961234913549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082F00AtanArgument = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23252731961234913549 : Int) * 428641742000000000 = (23252731961234913549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082F00U / q11EdgeS000G030082Y) = q11EdgeS000G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082F00LogK : Int := 3
def q11EdgeS000G030082F00LogDown : Rat := ((1160245836925 : Rat) / 1099511627776)
def q11EdgeS000G030082F00LogUp : Rat := ((580122918463 : Rat) / 549755813888)
def q11EdgeS000G030082F00LogY : Rat := ((60734209149 : Rat) / 2259757464701)
theorem q11EdgeS000G030082F00LogK_exact : logRed q11EdgeS000G030082F00LogArgument = q11EdgeS000G030082F00LogK := by
  have hBridge1 : q11EdgeS000G030082F00LogArgument = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30336712450172626005446266700297615399 : Int) * 540873277404020463662863663553503775401 + (256099478620339978904131067122043398959 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082F00LogArgument.num = (540873277404020463662863663553503775401 : Int) ∧ q11EdgeS000G030082F00LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-30336712450172626005446266700297615399) (256099478620339978904131067122043398959) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 540873277404020463662863663553503775401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (540873277404020463662863663553503775401 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 540873277404020463662863663553503775401 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (540873277404020463662863663553503775401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082F00LogArgument / pow2z (3 : Int)) = N3.frac (540873277404020463662863663553503775401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (540873277404020463662863663553503775401 : Int) * 3 ≤ (4 : Int) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427623103320104679931755502460288673797 rfl
  have hBridge42 : (q11EdgeS000G030082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (512560733883041517730086623280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512560733883041517730086623280199999999 rfl
  have hInt45 : (2 : Int) * 512560733883041517730086623280200000000 ≤ (540873277404020463662863663553503775401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597498364445978355528417744100111326203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 540873277404020463662863663553503775401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G030082F00LogDown_exact : rdn (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK) = q11EdgeS000G030082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogArgument = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512560733883041517730086623280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540873277404020463662863663553503775401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK) = N3.frac (540873277404020463662863663553503775401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512560733883041517730086623280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160245836925 : Int) * 512560733883041517730086623280200000000 ≤ (540873277404020463662863663553503775401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12828805502905514792902777930017138176 rfl
  have hInt18 : (540873277404020463662863663553503775401 : Int) * 1099511627776 < ((1160245836925 : Int)+1) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499731928380136002937183845350182861823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK)) = N3.frac (1160245836925) 1099511627776 := root129_rdn_cert (1160245836925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F00LogDown = N3.frac (1160245836925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160245836925 : Int) * 1099511627776 = (1160245836925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK)) = q11EdgeS000G030082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F00LogUp_exact : rup (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK) = q11EdgeS000G030082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogArgument = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512560733883041517730086623280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540873277404020463662863663553503775401 : Int) * 1 * (512560733883041517730086623280200000000 : Int) = (540873277404020463662863663553503775401 : Int) * 64070091735380189716260827910025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK) = N3.frac (540873277404020463662863663553503775401) (512560733883041517730086623280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512560733883041517730086623280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160245836926 : Int)-1) * 512560733883041517730086623280200000000 < (540873277404020463662863663553503775401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12828805502905514792902777930017138175 rfl
  have hInt18 : (540873277404020463662863663553503775401 : Int) * 1099511627776 ≤ (1160245836926 : Int) * 512560733883041517730086623280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499731928380136002937183845350182861824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK)) = N3.frac (1160245836926) 1099511627776 := root129_rup_cert (1160245836926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F00LogUp = N3.frac (580122918463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160245836926 : Int) * 549755813888 = (580122918463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082F00LogArgument / pow2z q11EdgeS000G030082F00LogK)) = q11EdgeS000G030082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F00LogY_exact : logCoordinate q11EdgeS000G030082F00LogDown = q11EdgeS000G030082F00LogY := by
  have hBridge1 : q11EdgeS000G030082F00LogDown = N3.frac (1160245836925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160245836925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60734209149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082F00LogDown - (1 : Rat)) = N3.frac (60734209149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160245836925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259757464701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082F00LogDown + (1 : Rat)) = N3.frac (2259757464701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60734209149 : Int) * 1099511627776 * (2259757464701 : Int) = (60734209149 : Int) * 1099511627776 * (2259757464701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082F00LogDown - (1 : Rat)) / (q11EdgeS000G030082F00LogDown + (1 : Rat))) = N3.frac (60734209149) (2259757464701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082F00LogDown = ((q11EdgeS000G030082F00LogDown - (1 : Rat)) / (q11EdgeS000G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082F00LogDown = N3.frac (60734209149) (2259757464701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt23 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60734209149 : Int) * 2259757464701 = (60734209149 : Int) * 2259757464701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082F00LogDown = q11EdgeS000G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082F00LogH0 : Rat := ((1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812 : Rat) / 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385)
def q11EdgeS000G030082F00LogH1 : Rat := ((261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081 : Rat) / 785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155)
def q11EdgeS000G030082F00LogH2 : Rat := ((10258546927242957554475088758307743552862739744960130949987049372594892436832 : Rat) / 51266268481577588228000768943018209413779442612676063176670646975128013207385)
def q11EdgeS000G030082F00LogH3 : Rat := ((287001439904153288759724714201779002934640268000871 : Rat) / 2007881341002326013508504874209518889519646776707677)
def q11EdgeS000G030082F00LogH4 : Rat := ((56204739589439394148951220 : Rat) / 505543876127917234840920699)
def q11EdgeS000G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F00LogP1 : Rat := ((3688644160954475304201 : Rat) / 5106503799271891261019401)
def q11EdgeS000G030082F00LogP2 : Rat := ((13606095746143545114321507338649591488248401 : Rat) / 26076381051978259915694868496227518045709698398801)
def q11EdgeS000G030082F00LogP3 : Rat := ((50188045627399912583926852702711545968287595738278432861126832601 : Rat) / 133159138913188540851950049202644699776050500292665099160183498636696138201)
def q11EdgeS000G030082F00LogP4 : Rat := ((185125841453225473654678494553261550877048707076077927868495800478137848494483079056801 : Rat) / 679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601)
def q11EdgeS000G030082F00LogP5 : Rat := ((682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001 : Rat) / 3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001)
def q11EdgeS000G030082F00LogP6 : Rat := ((2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201 : Rat) / 17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401)
theorem q11EdgeS000G030082F00LogH6_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 6 0 = q11EdgeS000G030082F00LogH6 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082F00LogH5_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 5 1 = q11EdgeS000G030082F00LogH5 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5106503799271891261019401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH6)) = q11EdgeS000G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 5 0 q11EdgeS000G030082F00LogH6 q11EdgeS000G030082F00LogH5 q11EdgeS000G030082F00LogH6_exact hBridge32
theorem q11EdgeS000G030082F00LogH4_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 4 2 = q11EdgeS000G030082F00LogH4 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH4 = N3.frac (56204739589439394148951220) (505543876127917234840920699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56171541791990803871213411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (1 : Int) * (56171541791990803871213411 : Int) = (3688644160954475304201 : Int) * 5106503799271891261019401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH5) = N3.frac (3688644160954475304201) (56171541791990803871213411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56171541791990803871213411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505543876127917234840920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56171541791990803871213411 + (3688644160954475304201 : Int) * 9) * (505543876127917234840920699 : Int) = (56204739589439394148951220 : Int) * 9 * 56171541791990803871213411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH5)) = N3.frac (56204739589439394148951220) (505543876127917234840920699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505543876127917234840920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505543876127917234840920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56204739589439394148951220 : Int) * 505543876127917234840920699 = (56204739589439394148951220 : Int) * 505543876127917234840920699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH5)) = q11EdgeS000G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 4 1 q11EdgeS000G030082F00LogH5 q11EdgeS000G030082F00LogH4 q11EdgeS000G030082F00LogH5_exact hBridge32
theorem q11EdgeS000G030082F00LogH3_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 3 3 = q11EdgeS000G030082F00LogH3 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH3 = N3.frac (287001439904153288759724714201779002934640268000871) (2007881341002326013508504874209518889519646776707677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH4 = N3.frac (56204739589439394148951220) (505543876127917234840920699) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505543876127917234840920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286840191571760859072643553458502698502806682386811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (56204739589439394148951220 : Int) * (286840191571760859072643553458502698502806682386811 : Int) = (23035476056061383868737249039472061690512230580 : Int) * 5106503799271891261019401 * 505543876127917234840920699 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH4) = N3.frac (23035476056061383868737249039472061690512230580) (286840191571760859072643553458502698502806682386811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286840191571760859072643553458502698502806682386811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2007881341002326013508504874209518889519646776707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286840191571760859072643553458502698502806682386811 + (23035476056061383868737249039472061690512230580 : Int) * 7) * (2007881341002326013508504874209518889519646776707677 : Int) = (287001439904153288759724714201779002934640268000871 : Int) * 7 * 286840191571760859072643553458502698502806682386811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH4)) = N3.frac (287001439904153288759724714201779002934640268000871) (2007881341002326013508504874209518889519646776707677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2007881341002326013508504874209518889519646776707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2007881341002326013508504874209518889519646776707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287001439904153288759724714201779002934640268000871 : Int) * 2007881341002326013508504874209518889519646776707677 = (287001439904153288759724714201779002934640268000871 : Int) * 2007881341002326013508504874209518889519646776707677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH4)) = q11EdgeS000G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 3 2 q11EdgeS000G030082F00LogH4 q11EdgeS000G030082F00LogH3 q11EdgeS000G030082F00LogH4_exact hBridge32
theorem q11EdgeS000G030082F00LogH2_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 2 4 = q11EdgeS000G030082F00LogH2 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH2 = N3.frac (10258546927242957554475088758307743552862739744960130949987049372594892436832) (51266268481577588228000768943018209413779442612676063176670646975128013207385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH3 = N3.frac (287001439904153288759724714201779002934640268000871) (2007881341002326013508504874209518889519646776707677) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2007881341002326013508504874209518889519646776707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10253253696315517645600153788603641882755888522535212635334129395025602641477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (287001439904153288759724714201779002934640268000871 : Int) * (10253253696315517645600153788603641882755888522535212635334129395025602641477 : Int) = (1058646185487981774986993940820334021370244484983662930583995513857959071 : Int) * 5106503799271891261019401 * 2007881341002326013508504874209518889519646776707677 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH3) = N3.frac (1058646185487981774986993940820334021370244484983662930583995513857959071) (10253253696315517645600153788603641882755888522535212635334129395025602641477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10253253696315517645600153788603641882755888522535212635334129395025602641477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51266268481577588228000768943018209413779442612676063176670646975128013207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10253253696315517645600153788603641882755888522535212635334129395025602641477 + (1058646185487981774986993940820334021370244484983662930583995513857959071 : Int) * 5) * (51266268481577588228000768943018209413779442612676063176670646975128013207385 : Int) = (10258546927242957554475088758307743552862739744960130949987049372594892436832 : Int) * 5 * 10253253696315517645600153788603641882755888522535212635334129395025602641477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH3)) = N3.frac (10258546927242957554475088758307743552862739744960130949987049372594892436832) (51266268481577588228000768943018209413779442612676063176670646975128013207385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51266268481577588228000768943018209413779442612676063176670646975128013207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51266268481577588228000768943018209413779442612676063176670646975128013207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10258546927242957554475088758307743552862739744960130949987049372594892436832 : Int) * 51266268481577588228000768943018209413779442612676063176670646975128013207385 = (10258546927242957554475088758307743552862739744960130949987049372594892436832 : Int) * 51266268481577588228000768943018209413779442612676063176670646975128013207385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH3)) = q11EdgeS000G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 2 3 q11EdgeS000G030082F00LogH3 q11EdgeS000G030082F00LogH2 q11EdgeS000G030082F00LogH3_exact hBridge32
theorem q11EdgeS000G030082F00LogH1_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 1 5 = q11EdgeS000G030082F00LogH1 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH1 = N3.frac (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081) (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH2 = N3.frac (10258546927242957554475088758307743552862739744960130949987049372594892436832) (51266268481577588228000768943018209413779442612676063176670646975128013207385) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51266268481577588228000768943018209413779442612676063176670646975128013207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (10258546927242957554475088758307743552862739744960130949987049372594892436832 : Int) * (261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385 : Int) = (37840129223052209983482873739856051110507055135439636503974095888959498099866441852504097376731232 : Int) * 5106503799271891261019401 * 51266268481577588228000768943018209413779442612676063176670646975128013207385 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH2) = N3.frac (37840129223052209983482873739856051110507055135439636503974095888959498099866441852504097376731232) (261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385 + (37840129223052209983482873739856051110507055135439636503974095888959498099866441852504097376731232 : Int) * 3) * (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 : Int) = (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081 : Int) * 3 * 261791394775668766184758907389904672263740587671470861876707031318028234244277655724960020746721476385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH2)) = N3.frac (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081) (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081 : Int) * 785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 = (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081 : Int) * 785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH2)) = q11EdgeS000G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 1 4 q11EdgeS000G030082F00LogH2 q11EdgeS000G030082F00LogH1 q11EdgeS000G030082F00LogH2_exact hBridge32
theorem q11EdgeS000G030082F00LogH0_exact : hsum (q11EdgeS000G030082F00LogY ^ 2) 0 6 = q11EdgeS000G030082F00LogH0 := by
  have hBridge1 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt2 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge6 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge8 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F00LogH0 = N3.frac (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812) (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F00LogH1 = N3.frac (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081) (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155) := rfl
  have hInt19 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3688644160954475304201 : Int) * (261904915163337922814709356011124240417072108836877180786218953605695112738577255050517533038851670081 : Int) * (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) = (322024678680841216223090829876307831728329205290707121913393893038919942811694115696044839641216517306756464237426455103427 : Int) * 5106503799271891261019401 * 785374184327006298554276722169714016791221763014412585630121093954084702732832967174880062240164429155 := rfl
  have hBridge23 : ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH1) = N3.frac (322024678680841216223090829876307831728329205290707121913393893038919942811694115696044839641216517306756464237426455103427) (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 + (322024678680841216223090829876307831728329205290707121913393893038919942811694115696044839641216517306756464237426455103427 : Int) * 1) * (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) = (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812 : Int) * 1 * 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH1)) = N3.frac (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812) (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812 : Int) * 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 = (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812 : Int) * 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F00LogY ^ 2) * q11EdgeS000G030082F00LogH1)) = q11EdgeS000G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 0 5 q11EdgeS000G030082F00LogH1 q11EdgeS000G030082F00LogH0 q11EdgeS000G030082F00LogH1_exact hBridge32
theorem q11EdgeS000G030082F00LogP0_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F00LogP0 := by
  have hBridge1 : q11EdgeS000G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082F00LogP1_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F00LogP1 := by
  have hBridge1 : q11EdgeS000G030082F00LogP1 = N3.frac (3688644160954475304201) (5106503799271891261019401) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3688644160954475304201 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 1 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP0 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3688644160954475304201 : Int) * 5106503799271891261019401 = (3688644160954475304201 : Int) * 5106503799271891261019401 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP0 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 0 q11EdgeS000G030082F00LogP0 q11EdgeS000G030082F00LogP1 q11EdgeS000G030082F00LogP0_exact hBridge19
theorem q11EdgeS000G030082F00LogP2_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F00LogP2 := by
  have hBridge1 : q11EdgeS000G030082F00LogP2 = N3.frac (13606095746143545114321507338649591488248401) (26076381051978259915694868496227518045709698398801) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP1 = N3.frac (3688644160954475304201) (5106503799271891261019401) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26076381051978259915694868496227518045709698398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3688644160954475304201 : Int) * (3688644160954475304201 : Int) * (26076381051978259915694868496227518045709698398801 : Int) = (13606095746143545114321507338649591488248401 : Int) * 5106503799271891261019401 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP1 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (13606095746143545114321507338649591488248401) (26076381051978259915694868496227518045709698398801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26076381051978259915694868496227518045709698398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26076381051978259915694868496227518045709698398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13606095746143545114321507338649591488248401 : Int) * 26076381051978259915694868496227518045709698398801 = (13606095746143545114321507338649591488248401 : Int) * 26076381051978259915694868496227518045709698398801 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP1 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 1 q11EdgeS000G030082F00LogP1 q11EdgeS000G030082F00LogP2 q11EdgeS000G030082F00LogP1_exact hBridge19
theorem q11EdgeS000G030082F00LogP3_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F00LogP3 := by
  have hBridge1 : q11EdgeS000G030082F00LogP3 = N3.frac (50188045627399912583926852702711545968287595738278432861126832601) (133159138913188540851950049202644699776050500292665099160183498636696138201) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP2 = N3.frac (13606095746143545114321507338649591488248401) (26076381051978259915694868496227518045709698398801) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (26076381051978259915694868496227518045709698398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133159138913188540851950049202644699776050500292665099160183498636696138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13606095746143545114321507338649591488248401 : Int) * (3688644160954475304201 : Int) * (133159138913188540851950049202644699776050500292665099160183498636696138201 : Int) = (50188045627399912583926852702711545968287595738278432861126832601 : Int) * 26076381051978259915694868496227518045709698398801 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP2 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (50188045627399912583926852702711545968287595738278432861126832601) (133159138913188540851950049202644699776050500292665099160183498636696138201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133159138913188540851950049202644699776050500292665099160183498636696138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133159138913188540851950049202644699776050500292665099160183498636696138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50188045627399912583926852702711545968287595738278432861126832601 : Int) * 133159138913188540851950049202644699776050500292665099160183498636696138201 = (50188045627399912583926852702711545968287595738278432861126832601 : Int) * 133159138913188540851950049202644699776050500292665099160183498636696138201 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP2 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 2 q11EdgeS000G030082F00LogP2 q11EdgeS000G030082F00LogP3 q11EdgeS000G030082F00LogP2_exact hBridge19
theorem q11EdgeS000G030082F00LogP4_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F00LogP4 := by
  have hBridge1 : q11EdgeS000G030082F00LogP4 = N3.frac (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801) (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP3 = N3.frac (50188045627399912583926852702711545968287595738278432861126832601) (133159138913188540851950049202644699776050500292665099160183498636696138201) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (133159138913188540851950049202644699776050500292665099160183498636696138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50188045627399912583926852702711545968287595738278432861126832601 : Int) * (3688644160954475304201 : Int) * (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 : Int) = (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801 : Int) * 133159138913188540851950049202644699776050500292665099160183498636696138201 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP3 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801) (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801 : Int) * 679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 = (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801 : Int) * 679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP3 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 3 q11EdgeS000G030082F00LogP3 q11EdgeS000G030082F00LogP4 q11EdgeS000G030082F00LogP3_exact hBridge19
theorem q11EdgeS000G030082F00LogP5_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F00LogP5 := by
  have hBridge1 : q11EdgeS000G030082F00LogP5 = N3.frac (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001) (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP4 = N3.frac (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801) (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185125841453225473654678494553261550877048707076077927868495800478137848494483079056801 : Int) * (3688644160954475304201 : Int) * (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 : Int) = (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001 : Int) * 679977648767970821259114045168583564321404123822002238640797483942930478556565339545350703238237601 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP4 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001) (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001 : Int) * 3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 = (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001 : Int) * 3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP4 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 4 q11EdgeS000G030082F00LogP4 q11EdgeS000G030082F00LogP5 q11EdgeS000G030082F00LogP4_exact hBridge19
theorem q11EdgeS000G030082F00LogP6_exact : (q11EdgeS000G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F00LogP6 := by
  have hBridge1 : q11EdgeS000G030082F00LogP6 = N3.frac (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201) (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401) := rfl
  have hBridge2 : q11EdgeS000G030082F00LogP5 = N3.frac (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001) (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001) := rfl
  have hBridge3 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hInt4 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge8 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge10 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge9.trans hBridge8
  have hInt11 : (3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (682863354118224100396097165490671595910745631761813627372561503870472647209801425973470703685147266632921001 : Int) * (3688644160954475304201 : Int) * (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 : Int) = (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201 : Int) * 3472308446853610648669346764394723094043156229788857697653700837759356007328729674616113103085736405114346752747029908697001 * 5106503799271891261019401 := rfl
  have hBridge15 : (q11EdgeS000G030082F00LogP5 * (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201) (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201 : Int) * 17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 = (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201 : Int) * 17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 := rfl
  have hBridge19 : (q11EdgeS000G030082F00LogP5 * (q11EdgeS000G030082F00LogY ^ 2)) = q11EdgeS000G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00LogY ^ 2) 5 q11EdgeS000G030082F00LogP5 q11EdgeS000G030082F00LogP6 q11EdgeS000G030082F00LogP5_exact hBridge19
def q11EdgeS000G030082F00LogPositive : QI := ⟨((586371570417 : Rat) / 274877906944), ((1172743140835 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082F00LogPositive_exact : logPos q11EdgeS000G030082F00LogArgument q11EdgeS000G030082F00LogK = q11EdgeS000G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082F00LogArgument q11EdgeS000G030082F00LogK q11EdgeS000G030082F00LogDown q11EdgeS000G030082F00LogUp q11EdgeS000G030082F00LogY q11EdgeS000G030082F00LogH0 q11EdgeS000G030082F00LogP6 q11EdgeS000G030082F00LogPositive
    q11EdgeS000G030082F00LogDown_exact q11EdgeS000G030082F00LogUp_exact q11EdgeS000G030082F00LogY_exact q11EdgeS000G030082F00LogH0_exact q11EdgeS000G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00LogDown = N3.frac (1160245836925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082F00LogUp = N3.frac (580122918463) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082F00LogY = N3.frac (60734209149) (2259757464701) := rfl
  have hBridge7 : q11EdgeS000G030082F00LogH0 = N3.frac (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812) (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385) := rfl
  have hBridge8 : q11EdgeS000G030082F00LogP6 = N3.frac (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201) (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160245836925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160245836924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259757464701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259757464700 rfl
  have hInt15 : (0 : Int) * 2259757464701 ≤ (60734209149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60734209149 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G030082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60734209149 : Int) * (1337160776717320940953921595121844699038343477674000920718588216430390982764372618842899589527649732486330256271843941303448812 : Int) * (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) = (81211402278989059678852953729877814090091711943552783958541304108690244147055060818573522043978528971238681567900938931012139823023580988 : Int) * 2259757464701 * 1336838752038640099737698504291968391206615148468710213596674822537352062821560924727203544688008515969023499807606514848345385 := rfl
  have hBridge21 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0) = N3.frac (81211402278989059678852953729877814090091711943552783958541304108690244147055060818573522043978528971238681567900938931012139823023580988) (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (81211402278989059678852953729877814090091711943552783958541304108690244147055060818573522043978528971238681567900938931012139823023580988 : Int) * (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) = (162422804557978119357705907459755628180183423887105567917082608217380488294110121637147044087957057942477363135801877862024279646047161976 : Int) * 1 * 3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) = N3.frac (162422804557978119357705907459755628180183423887105567917082608217380488294110121637147044087957057942477363135801877862024279646047161976) (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40068564704194064607253234837170051439389787494664860406328928419607225477468816081376645012723029030175602911945883211355615017783682880332578951308329120061101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60734209149 : Int) * (2518839923897975485147024630623173723358914366778423432136804125054529228337525743523939996004140976261129383124945089430676425201 : Int) * (40068564704194064607253234837170051439389787494664860406328928419607225477468816081376645012723029030175602911945883211355615017783682880332578951308329120061101 : Int) = (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 2259757464701 * 17731356276101842696560219485077154979296796717728556159423846271606389189504957094605118246178670942362845794919134874519127363637186596066891516401 := rfl
  have hBridge31 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) = N3.frac (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949) (40068564704194064607253234837170051439389787494664860406328928419607225477468816081376645012723029030175602911945883211355615017783682880332578951308329120061101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259757464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60734209149 : Int) * (60734209149 : Int) * (5106503799271891261019401 : Int) = (3688644160954475304201 : Int) * 2259757464701 * 2259757464701 := rfl
  have hBridge36 : (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) = N3.frac (3688644160954475304201) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G030082F00LogY ^ 2) = (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogY) := pow_two q11EdgeS000G030082F00LogY
  have hBridge38 : (q11EdgeS000G030082F00LogY ^ 2) = N3.frac (3688644160954475304201) (5106503799271891261019401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5106503799271891261019401 - (3688644160954475304201 : Int) * 1) * (5106503799271891261019401 : Int) = (5102815155110936785715200 : Int) * 1 * 5106503799271891261019401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2)) = N3.frac (5102815155110936785715200) (5106503799271891261019401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40068564704194064607253234837170051439389787494664860406328928419607225477468816081376645012723029030175602911945883211355615017783682880332578951308329120061101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5106503799271891261019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40039621481385726379273035531705080395328136950511083243455881336572785608032280297112656364640709418925324363110664752543397696017879187785251360444477813555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5102815155110936785715200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 5106503799271891261019401 * (40039621481385726379273035531705080395328136950511083243455881336572785608032280297112656364640709418925324363110664752543397696017879187785251360444477813555200 : Int) = (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 40068564704194064607253234837170051439389787494664860406328928419607225477468816081376645012723029030175602911945883211355615017783682880332578951308329120061101 * (5102815155110936785715200 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))) = N3.frac (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949) (40039621481385726379273035531705080395328136950511083243455881336572785608032280297112656364640709418925324363110664752543397696017879187785251360444477813555200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40039621481385726379273035531705080395328136950511083243455881336572785608032280297112656364640709418925324363110664752543397696017879187785251360444477813555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * (20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 : Int) = (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 1 * 40039621481385726379273035531705080395328136950511083243455881336572785608032280297112656364640709418925324363110664752543397696017879187785251360444477813555200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2)))) = N3.frac (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949) (20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G030082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G030082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G030082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G030082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((580122918463 : Int) * 1099511627776 - (1160245836925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160245836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160245836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160245836925 : Int) = (1 : Int) * 1099511627776 * (1160245836925 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) / q11EdgeS000G030082F00LogDown) = N3.frac (1) (1160245836925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((162422804557978119357705907459755628180183423887105567917082608217380488294110121637147044087957057942477363135801877862024279646047161976 : Int) * 20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 - (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885) * (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) = (11840193551915321248051662728889344268851594742071075752572456280355980007222379944874509037463595286009032341817343724080426221177008916828369263648924319499921 : Int) * 3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 * 20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) = N3.frac (11840193551915321248051662728889344268851594742071075752572456280355980007222379944874509037463595286009032341817343724080426221177008916828369263648924319499921) (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G030082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11840193551915321248051662728889344268851594742071075752572456280355980007222379944874509037463595286009032341817343724080426221177008916828369263648924319499921 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) * (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Int) = (8960160842329583764568366114623315029052515394021085569938550482898430944613682030141024818251574337904063838556328184586229233296232762886315446060246822532474415624363110797 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogK : Rat) * L2.lo)) = N3.frac (8960160842329583764568366114623315029052515394021085569938550482898430944613682030141024818251574337904063838556328184586229233296232762886315446060246822532474415624363110797) (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((162422804557978119357705907459755628180183423887105567917082608217380488294110121637147044087957057942477363135801877862024279646047161976 : Int) * 20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 + (152979750750870886452594136931322303120641371945501666067879069711507729183584866072354704005841722322324475993659766260623211344701188363949 : Int) * 3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885) * (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) = (11840193551915321251417217245408503770808665754560166421226566463157016660715719478527679079502462339600835829945861615171564693037523774562079913232350463506799 : Int) * 3020931349020886146971055347171538258789890390163473294704686075540925793355502995820954582189754480082858016175926859268707478712393754885 * 20019810740692863189636517765852540197664068475255541621727940668286392804016140148556328182320354709462662181555332376271698848008939593892625680222238906777600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) = N3.frac (11840193551915321251417217245408503770808665754560166421226566463157016660715719478527679079502462339600835829945861615171564693037523774562079913232350463506799) (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160245836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11840193551915321251417217245408503770808665754560166421226566463157016660715719478527679079502462339600835829945861615171564693037523774562079913232350463506799 : Int) * 1160245836925 + (1 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) * (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) = (11840193552105124059700731651767253132907246716184162599675781335214082669180467171028155268301453328064471425769044003098415177598669822156288423288296926460271 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 * 1160245836925 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) / q11EdgeS000G030082F00LogDown)) = N3.frac (11840193552105124059700731651767253132907246716184162599675781335214082669180467171028155268301453328064471425769044003098415177598669822156288423288296926460271) (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G030082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11840193552105124059700731651767253132907246716184162599675781335214082669180467171028155268301453328064471425769044003098415177598669822156288423288296926460271 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600) * (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Int) = (8960160842333203965913995285562203070535701296814707027489099786230598294152010377694413360300417543679473497254758665246291199399080565501383599854033207373607660090140200563 : Int) * 220217918147621495086001695424377942174304753227810957839007347351150320844177541634119610005523901804089283997108656138988687328098335532818882482444627974553600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) / q11EdgeS000G030082F00LogDown)) + ((q11EdgeS000G030082F00LogK : Rat) * L2.hi)) = N3.frac (8960160842333203965913995285562203070535701296814707027489099786230598294152010377694413360300417543679473497254758665246291199399080565501383599854033207373607660090140200563) (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345486281668 : Int) * 4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 ≤ (8960160842329583764568366114623315029052515394021085569938550482898430944613682030141024818251574337904063838556328184586229233296232762886315446060246822532474415624363110797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3168785696718468665882397875315048128777319412820696393964431274124126387320329593832581391929958598519926854463040312223317206344131770070997595183794448217851315696510697472 rfl
  have hInt114 : (8960160842329583764568366114623315029052515394021085569938550482898430944613682030141024818251574337904063838556328184586229233296232762886315446060246822532474415624363110797 : Int) * 1099511627776 < ((2345486281668 : Int)+1) * 4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031537754278340246127827333432394921117104133547157873899936160399462190792797955035971960531358498268275126072631992673775371172392268869792247086954223782148684303489302527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogK : Rat) * L2.lo))) = N3.frac (2345486281668) 1099511627776 := root129_rdn_cert (2345486281668 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345486281670 : Int)-1) * 4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 < (8960160842333203965913995285562203070535701296814707027489099786230598294152010377694413360300417543679473497254758665246291199399080565501383599854033207373607660090140200563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2948915720131255075758317377165950393913730447818992435794167152527501329597704977675043319387439610475620160846187270095347111305943054115385584013830559292562809079241637887 rfl
  have hInt118 : (8960160842333203965913995285562203070535701296814707027489099786230598294152010377694413360300417543679473497254758665246291199399080565501383599854033207373607660090140200563 : Int) * 1099511627776 ≤ (2345486281670 : Int) * 4200323450996808912010225208747443049894423546367854267864367434523588578113127548868553352461317096788201980535672304897092577516524038940789842270748672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1251407730865553836251907831581492655980693098548861832070200281996087248515422571193510033073877486312581819689485034801745466210580984825404258256918112707437190920758362112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) / q11EdgeS000G030082F00LogDown)) + ((q11EdgeS000G030082F00LogK : Rat) * L2.hi))) = N3.frac (2345486281670) 1099511627776 := root129_rup_cert (2345486281670 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G030082F00LogPositive.lo = N3.frac (586371570417) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G030082F00LogPositive.hi = N3.frac (1172743140835) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345486281668 : Int) * 274877906944 = (586371570417 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogK : Rat) * L2.lo))) = q11EdgeS000G030082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345486281670 : Int) * 549755813888 = (1172743140835 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F00LogY * q11EdgeS000G030082F00LogP6) / ((1 : Rat) - (q11EdgeS000G030082F00LogY ^ 2))))) + ((q11EdgeS000G030082F00LogUp - q11EdgeS000G030082F00LogDown) / q11EdgeS000G030082F00LogDown)) + ((q11EdgeS000G030082F00LogK : Rat) * L2.hi))) = q11EdgeS000G030082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G030082F00LogValue : QI := ⟨((586371570417 : Rat) / 274877906944), ((1172743140835 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082F00LogValue_exact : logI q11EdgeS000G030082F00LogArgument = q11EdgeS000G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082F00LogArgument q11EdgeS000G030082F00LogK q11EdgeS000G030082F00LogPositive q11EdgeS000G030082F00LogValue q11EdgeS000G030082F00LogK_exact q11EdgeS000G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00LogArgument = N3.frac (540873277404020463662863663553503775401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (540873277404020463662863663553503775401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540873277404020463662863663553503775400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F00LogPositive.lo = N3.frac (586371570417) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G030082F00LogPositive.hi = N3.frac (1172743140835) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G030082F00LogValue.lo = N3.frac (586371570417) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G030082F00LogValue.hi = N3.frac (1172743140835) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586371570417 : Int) * 274877906944 = (586371570417 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G030082F00LogPositive.lo = q11EdgeS000G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172743140835 : Int) * 549755813888 = (1172743140835 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G030082F00LogPositive.hi = q11EdgeS000G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082F00AtanMagnitude : Rat := ((23252731961234913549 : Rat) / 428641742000000000)
def q11EdgeS000G030082F00AtanReduced : Rat := ((428641742000000000 : Rat) / 23252731961234913549)
def q11EdgeS000G030082F00AtanRatio : Rat := ((428641742000000000 : Rat) / 23252731961234913549)
def q11EdgeS000G030082F00AtanDown : Rat := ((10134219503 : Rat) / 549755813888)
def q11EdgeS000G030082F00AtanUp : Rat := ((20268439007 : Rat) / 1099511627776)
def q11EdgeS000G030082F00AtanIndex : Nat := 0
theorem q11EdgeS000G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082F00AtanArgument = q11EdgeS000G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082F00AtanArgument = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (23252731961234913549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23252731961234913549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082F00AtanMagnitude = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23252731961234913549 : Int) * 428641742000000000 = (23252731961234913549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082F00AtanArgument = q11EdgeS000G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082F00AtanMagnitude = q11EdgeS000G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G030082F00AtanMagnitude = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (23252731961234913549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22824090219234913548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (23252731961234913549 : Int) = (428641742000000000 : Int) * 1 * (23252731961234913549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082F00AtanMagnitude) = N3.frac (428641742000000000) (23252731961234913549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082F00AtanReduced = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hInt14 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 23252731961234913549 = (428641742000000000 : Int) * 23252731961234913549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082F00AtanMagnitude) = q11EdgeS000G030082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082F00AtanIndex_exact : atIdx q11EdgeS000G030082F00AtanReduced = q11EdgeS000G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G030082F00AtanReduced = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23252731961234913549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23252731961234913548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 23252731961234913549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19823598025234913548 rfl
  have hBridge13 : q11EdgeS000G030082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082F00AtanIndex]
theorem q11EdgeS000G030082F00AtanRatio_exact : (q11EdgeS000G030082F00AtanReduced - (q11EdgeS000G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082F00AtanReduced * ((q11EdgeS000G030082F00AtanIndex : Rat) / 4)) = q11EdgeS000G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G030082F00AtanReduced = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 23252731961234913549) * (23252731961234913549 : Int) = (428641742000000000 : Int) * 23252731961234913549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082F00AtanReduced - ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (23252731961234913549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23252731961234913549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082F00AtanReduced * ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082F00AtanReduced * ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (23252731961234913549 : Int) = (428641742000000000 : Int) * 23252731961234913549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F00AtanReduced - ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F00AtanReduced * ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (23252731961234913549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082F00AtanRatio = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hInt35 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23252731961234913549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 23252731961234913549 = (428641742000000000 : Int) * 23252731961234913549 := rfl
  have hBridge38 : ((q11EdgeS000G030082F00AtanReduced - ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F00AtanReduced * ((q11EdgeS000G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082F00AtanDown_exact : rdn q11EdgeS000G030082F00AtanRatio = q11EdgeS000G030082F00AtanDown := by
  have hBridge1 : q11EdgeS000G030082F00AtanRatio = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hInt2 : 0 < (23252731961234913549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20268439006 : Int) * 23252731961234913549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3624086410507706 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((20268439006 : Int)+1) * 23252731961234913549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23249107874824405842 rfl
  have hBridge5 : (rdn q11EdgeS000G030082F00AtanRatio) = N3.frac (20268439006) 1099511627776 := root129_rdn_cert (20268439006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20268439006 : Int) * 549755813888 = (10134219503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082F00AtanRatio) = q11EdgeS000G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082F00AtanUp_exact : rup q11EdgeS000G030082F00AtanRatio = q11EdgeS000G030082F00AtanUp := by
  have hBridge1 : q11EdgeS000G030082F00AtanRatio = N3.frac (428641742000000000) (23252731961234913549) := rfl
  have hInt2 : 0 < (23252731961234913549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20268439007 : Int)-1) * 23252731961234913549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3624086410507705 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (20268439007 : Int) * 23252731961234913549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23249107874824405843 rfl
  have hBridge5 : (rup q11EdgeS000G030082F00AtanRatio) = N3.frac (20268439007) 1099511627776 := root129_rup_cert (20268439007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F00AtanUp = N3.frac (20268439007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20268439007 : Int) * 1099511627776 = (20268439007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082F00AtanRatio) = q11EdgeS000G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082F00AtanH0 : Rat := ((8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G030082F00AtanH1 : Rat := ((9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G030082F00AtanH2 : Rat := ((19126998389804197772757077703463744260845274595809917436544821228653193637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G030082F00AtanH3 : Rat := ((9040651973405900906926758065611360414018090251775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G030082F00AtanH4 : Rat := ((3323621682295815360338903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F00AtanP1 : Rat := ((102702404934985567009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G030082F00AtanP2 : Rat := ((10547783979429747748452789787141229206081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G030082F00AtanP3 : Rat := ((1083282781422147427575257882715025288577656725132874695781729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G030082F00AtanP4 : Rat := ((111255746876714845273467999436626397547423826162467674964475135878144269567378561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G030082F00AtanP5 : Rat := ((11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G030082F00AtanP6 : Rat := ((1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G030082F00AtanH6_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 6 0 = q11EdgeS000G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082F00AtanH5_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 5 1 = q11EdgeS000G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102702404934985567009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH6)) = q11EdgeS000G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 5 0 q11EdgeS000G030082F00AtanH6 q11EdgeS000G030082F00AtanH5 q11EdgeS000G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_897480cc57d52b7d : q11EdgeS000G030082F00AtanH4 = N3.frac (3323621682295815360338903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanH4_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 4 2 = q11EdgeS000G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH4 = N3.frac (3323621682295815360338903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_897480cc57d52b7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102702404934985567009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-102702404934985567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH5) = N3.frac (-102702404934985567009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-102702404934985567009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323621682295815360338903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH5)) = N3.frac (3323621682295815360338903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323621682295815360338903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323621682295815360338903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH5)) = q11EdgeS000G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 4 1 q11EdgeS000G030082F00AtanH5 q11EdgeS000G030082F00AtanH4 q11EdgeS000G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c5673b59e948f87 : q11EdgeS000G030082F00AtanH3 = N3.frac (9040651973405900906926758065611360414018090251775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanH3_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 3 3 = q11EdgeS000G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH3 = N3.frac (9040651973405900906926758065611360414018090251775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0c5673b59e948f87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH4 = N3.frac (3323621682295815360338903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_897480cc57d52b7d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102702404934985567009 : Int) * (3323621682295815360338903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-341343939865842779791690974377252871856051127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH4) = N3.frac (-341343939865842779791690974377252871856051127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-341343939865842779791690974377252871856051127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040651973405900906926758065611360414018090251775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH4)) = N3.frac (9040651973405900906926758065611360414018090251775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040651973405900906926758065611360414018090251775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040651973405900906926758065611360414018090251775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH4)) = q11EdgeS000G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 3 2 q11EdgeS000G030082F00AtanH4 q11EdgeS000G030082F00AtanH3 q11EdgeS000G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ad85eb1961664e4 : q11EdgeS000G030082F00AtanH2 = N3.frac (19126998389804197772757077703463744260845274595809917436544821228653193637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanH2_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 2 4 = q11EdgeS000G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH2 = N3.frac (19126998389804197772757077703463744260845274595809917436544821228653193637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ad85eb1961664e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH3 = N3.frac (9040651973405900906926758065611360414018090251775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0c5673b59e948f87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-102702404934985567009 : Int) * (9040651973405900906926758065611360414018090251775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-928496699849009202413109353634058669839895009278818873139183943690975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH3) = N3.frac (-928496699849009202413109353634058669839895009278818873139183943690975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-928496699849009202413109353634058669839895009278818873139183943690975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126998389804197772757077703463744260845274595809917436544821228653193637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH3)) = N3.frac (19126998389804197772757077703463744260845274595809917436544821228653193637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126998389804197772757077703463744260845274595809917436544821228653193637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126998389804197772757077703463744260845274595809917436544821228653193637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH3)) = q11EdgeS000G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 2 3 q11EdgeS000G030082F00AtanH3 q11EdgeS000G030082F00AtanH2 q11EdgeS000G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5ba531f57e43e05 : q11EdgeS000G030082F00AtanH1 = N3.frac (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanH1_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 1 5 = q11EdgeS000G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH1 = N3.frac (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5ba531f57e43e05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH2 = N3.frac (19126998389804197772757077703463744260845274595809917436544821228653193637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ad85eb1961664e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102702404934985567009 : Int) * (19126998389804197772757077703463744260845274595809917436544821228653193637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1964388733820487635224905447210176892220933264030395513356309543926252123112249638109115921733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH2) = N3.frac (-1964388733820487635224905447210176892220933264030395513356309543926252123112249638109115921733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1964388733820487635224905447210176892220933264030395513356309543926252123112249638109115921733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH2)) = N3.frac (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH2)) = q11EdgeS000G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 1 4 q11EdgeS000G030082F00AtanH2 q11EdgeS000G030082F00AtanH1 q11EdgeS000G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_609ab75bf5730e0d : q11EdgeS000G030082F00AtanH0 = N3.frac (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanH0_exact : hsum (-q11EdgeS000G030082F00AtanDown ^ 2) 0 6 = q11EdgeS000G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge8 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (-102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F00AtanH0 = N3.frac (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_609ab75bf5730e0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F00AtanH1 = N3.frac (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5ba531f57e43e05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102702404934985567009 : Int) * (9635008370987473048170439432934948777662949860962274093896147819497729151301262106910801862249147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-989538531269131100816495844678559898358221964347855952393405665441336331353482622731163266027986300411259819821591323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH1) = N3.frac (-989538531269131100816495844678559898358221964347855952393405665441336331353482622731163266027986300411259819821591323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-989538531269131100816495844678559898358221964347855952393405665441336331353482622731163266027986300411259819821591323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH1)) = N3.frac (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F00AtanDown ^ 2)) * q11EdgeS000G030082F00AtanH1)) = q11EdgeS000G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F00AtanDown ^ 2) 0 5 q11EdgeS000G030082F00AtanH1 q11EdgeS000G030082F00AtanH0 q11EdgeS000G030082F00AtanH1_exact hBridge33
theorem q11EdgeS000G030082F00AtanP0_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db9ca72f473f8d41 : q11EdgeS000G030082F00AtanP1 = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP1_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP1 = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db9ca72f473f8d41
  have hBridge2 : q11EdgeS000G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP0 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102702404934985567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (102702404934985567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP0 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 0 q11EdgeS000G030082F00AtanP0 q11EdgeS000G030082F00AtanP1 q11EdgeS000G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_318deaea32e94531 : q11EdgeS000G030082F00AtanP2 = N3.frac (10547783979429747748452789787141229206081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP2_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP2 = N3.frac (10547783979429747748452789787141229206081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_318deaea32e94531
  have hBridge2 : q11EdgeS000G030082F00AtanP1 = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db9ca72f473f8d41
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102702404934985567009 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10547783979429747748452789787141229206081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP1 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (10547783979429747748452789787141229206081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10547783979429747748452789787141229206081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10547783979429747748452789787141229206081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP1 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 1 q11EdgeS000G030082F00AtanP1 q11EdgeS000G030082F00AtanP2 q11EdgeS000G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa4b0eeb2768dc8c : q11EdgeS000G030082F00AtanP3 = N3.frac (1083282781422147427575257882715025288577656725132874695781729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP3_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP3 = N3.frac (1083282781422147427575257882715025288577656725132874695781729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa4b0eeb2768dc8c
  have hBridge2 : q11EdgeS000G030082F00AtanP2 = N3.frac (10547783979429747748452789787141229206081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_318deaea32e94531
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10547783979429747748452789787141229206081 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1083282781422147427575257882715025288577656725132874695781729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP2 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (1083282781422147427575257882715025288577656725132874695781729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1083282781422147427575257882715025288577656725132874695781729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1083282781422147427575257882715025288577656725132874695781729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP2 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 2 q11EdgeS000G030082F00AtanP2 q11EdgeS000G030082F00AtanP3 q11EdgeS000G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_deaa34ce826748b2 : q11EdgeS000G030082F00AtanP4 = N3.frac (111255746876714845273467999436626397547423826162467674964475135878144269567378561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP4_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP4 = N3.frac (111255746876714845273467999436626397547423826162467674964475135878144269567378561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_deaa34ce826748b2
  have hBridge2 : q11EdgeS000G030082F00AtanP3 = N3.frac (1083282781422147427575257882715025288577656725132874695781729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa4b0eeb2768dc8c
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1083282781422147427575257882715025288577656725132874695781729 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (111255746876714845273467999436626397547423826162467674964475135878144269567378561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP3 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (111255746876714845273467999436626397547423826162467674964475135878144269567378561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111255746876714845273467999436626397547423826162467674964475135878144269567378561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (111255746876714845273467999436626397547423826162467674964475135878144269567378561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP3 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 3 q11EdgeS000G030082F00AtanP3 q11EdgeS000G030082F00AtanP4 q11EdgeS000G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e6225e980e91d2d : q11EdgeS000G030082F00AtanP5 = N3.frac (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP5_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP5 = N3.frac (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e6225e980e91d2d
  have hBridge2 : q11EdgeS000G030082F00AtanP4 = N3.frac (111255746876714845273467999436626397547423826162467674964475135878144269567378561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_deaa34ce826748b2
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111255746876714845273467999436626397547423826162467674964475135878144269567378561 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP4 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP4 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 4 q11EdgeS000G030082F00AtanP4 q11EdgeS000G030082F00AtanP5 q11EdgeS000G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0afb9545254ed675 : q11EdgeS000G030082F00AtanP6 = N3.frac (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanP6_exact : (q11EdgeS000G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G030082F00AtanP6 = N3.frac (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0afb9545254ed675
  have hBridge2 : q11EdgeS000G030082F00AtanP5 = N3.frac (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e6225e980e91d2d
  have hBridge3 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134219503 : Int) * (10134219503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102702404934985567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F00AtanDown ^ 2) = (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanDown) := pow_two q11EdgeS000G030082F00AtanDown
  have hBridge10 : (q11EdgeS000G030082F00AtanDown ^ 2) = N3.frac (102702404934985567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11426232767076623808608211386433357795051155826738637862893298684205766394502857204920230986335494049 : Int) * (102702404934985567009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F00AtanP5 * (q11EdgeS000G030082F00AtanDown ^ 2)) = N3.frac (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F00AtanP5 * (q11EdgeS000G030082F00AtanDown ^ 2)) = q11EdgeS000G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F00AtanDown ^ 2) 5 q11EdgeS000G030082F00AtanP5 q11EdgeS000G030082F00AtanP6 q11EdgeS000G030082F00AtanP5_exact hBridge19
def q11EdgeS000G030082F00AtanSeries : QI := ⟨((347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Rat) / (45045 * 2 ^ 507)), ((347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G030082F00AtanShifted : QI := ⟨((347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Rat) / (45045 * 2 ^ 507)), ((347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G030082F00AtanPositive : QI := ⟨((558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G030082F00AtanValue : QI := ⟨((1706842682535 : Rat) / 1099511627776), ((1706842682537 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee708a9c3abbb9fa : q11EdgeS000G030082F00AtanSeries.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_906862f0537f390c : q11EdgeS000G030082F00AtanSeries.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanSeries_exact : atser q11EdgeS000G030082F00AtanRatio = q11EdgeS000G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082F00AtanRatio q11EdgeS000G030082F00AtanDown q11EdgeS000G030082F00AtanUp q11EdgeS000G030082F00AtanH0 q11EdgeS000G030082F00AtanP6 q11EdgeS000G030082F00AtanSeries
    q11EdgeS000G030082F00AtanDown_exact q11EdgeS000G030082F00AtanUp_exact q11EdgeS000G030082F00AtanH0_exact q11EdgeS000G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00AtanDown = N3.frac (10134219503) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G030082F00AtanUp = N3.frac (20268439007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F00AtanH0 = N3.frac (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_609ab75bf5730e0d
  have hBridge7 : q11EdgeS000G030082F00AtanP6 = N3.frac (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0afb9545254ed675
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10134219503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10134219503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10134219503 : Int) * (8736799355581170579014183436763169237516124758654069597131820139660089923715867942564496521417250906204866563310617924837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (88540642423128530781415340298464876878925550806133240141572644521231467095655131134109604482722361334305782439415048420864513496011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) = N3.frac (88540642423128530781415340298464876878925550806133240141572644521231467095655131134109604482722361334305782439415048420864513496011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10134219503 : Int) * (1173501584525704039849651342567816449621616054582340533028603655843575910896377945005679874944849462734137030506410229441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) = N3.frac (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat)) = N3.frac (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((88540642423128530781415340298464876878925550806133240141572644521231467095655131134109604482722361334305782439415048420864513496011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) - ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat))) = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((88540642423128530781415340298464876878925550806133240141572644521231467095655131134109604482722361334305782439415048420864513496011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11892522644701792885450225823600899563879598390726267949205890825907066913467063582335622434440694474639363198432568513719686987823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (347876973309406013192473174141674117976944305222375611322673315979105862620009707521259783823811758724244643524384469984761377099210480897186202414700264487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) + ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat))) = N3.frac (347876973309406013192473174141674117976944305222375611322673315979105862620009707521259783823811758724244643524384469984761377099210480897186202414700264487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20268439007 : Int) * 549755813888 - (10134219503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G030082F00AtanUp - q11EdgeS000G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((347876973309406013192473174141674117976944305222375611322673315979105862620009707521259783823811758724244643524384469984761377099210480897186202414700264487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) + ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F00AtanUp - q11EdgeS000G030082F00AtanDown)) = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082F00AtanSeries.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee708a9c3abbb9fa
  have hBridge52 : q11EdgeS000G030082F00AtanSeries.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_906862f0537f390c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) - ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat))) = q11EdgeS000G030082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanH0) + ((q11EdgeS000G030082F00AtanDown * q11EdgeS000G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F00AtanUp - q11EdgeS000G030082F00AtanDown)) = q11EdgeS000G030082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6adf5e2dfc723b17 : q11EdgeS000G030082F00AtanShifted.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be1c587d91129a26 : q11EdgeS000G030082F00AtanShifted.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanShifted_exact : atanS q11EdgeS000G030082F00AtanReduced = q11EdgeS000G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082F00AtanReduced q11EdgeS000G030082F00AtanRatio q11EdgeS000G030082F00AtanIndex q11EdgeS000G030082F00AtanSeries q11EdgeS000G030082F00AtanShifted
    q11EdgeS000G030082F00AtanIndex_exact q11EdgeS000G030082F00AtanRatio_exact q11EdgeS000G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00AtanSeries.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee708a9c3abbb9fa
  have hBridge5 : q11EdgeS000G030082F00AtanSeries.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_906862f0537f390c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082F00AtanSeries.lo) = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082F00AtanSeries.hi) = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082F00AtanShifted.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6adf5e2dfc723b17
  have hBridge17 : q11EdgeS000G030082F00AtanShifted.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be1c587d91129a26
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082F00AtanSeries.lo) = q11EdgeS000G030082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082F00AtanSeries.hi) = q11EdgeS000G030082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8890eb7b72de30b2 : q11EdgeS000G030082F00AtanPositive.lo = N3.frac (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b0e19418e8a914d : q11EdgeS000G030082F00AtanPositive.hi = N3.frac (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F00AtanPositive_exact : atanP q11EdgeS000G030082F00AtanMagnitude = q11EdgeS000G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082F00AtanMagnitude q11EdgeS000G030082F00AtanReduced q11EdgeS000G030082F00AtanShifted q11EdgeS000G030082F00AtanPositive
    q11EdgeS000G030082F00AtanReduced_exact q11EdgeS000G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00AtanMagnitude = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (23252731961234913549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22824090219234913548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082F00AtanShifted.lo = N3.frac (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6adf5e2dfc723b17
  have hBridge24 : q11EdgeS000G030082F00AtanShifted.hi = N3.frac (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be1c587d91129a26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (347876973326571438418179212967673147178120230056658521886191824950108148416680223875646544365598769028504286571368650174258906558234584176540882689556446247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F00AtanShifted.hi) = N3.frac (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (347876973309406013192390758959746334552248135157418057088695630362258129583121710697836247850101431973619057660913795972052126312245343197386124983874651097 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F00AtanShifted.lo) = N3.frac (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082F00AtanPositive.lo = N3.frac (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8890eb7b72de30b2
  have hBridge46 : q11EdgeS000G030082F00AtanPositive.hi = N3.frac (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b0e19418e8a914d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F00AtanShifted.hi) = q11EdgeS000G030082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F00AtanShifted.lo) = q11EdgeS000G030082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082F00AtanValue_exact : atanI q11EdgeS000G030082F00AtanArgument = q11EdgeS000G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082F00AtanArgument q11EdgeS000G030082F00AtanMagnitude q11EdgeS000G030082F00AtanPositive q11EdgeS000G030082F00AtanValue
    q11EdgeS000G030082F00AtanMagnitude_exact q11EdgeS000G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00AtanArgument = N3.frac (23252731961234913549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (23252731961234913549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23252731961234913549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F00AtanPositive.lo = N3.frac (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8890eb7b72de30b2
  have hBridge10 : q11EdgeS000G030082F00AtanPositive.hi = N3.frac (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b0e19418e8a914d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706842682535 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100904108402682681813854471262523829681643575494113469608925133792101026883194078626659495699344667047163227274145896565876382011764168502974782513572945742201263275114496 rfl
  have hInt13 : (558827980787331860197967922796250093034583163676761769718364134849373661211771734074847585080914631669510689748876253331581773552517366370097197445737279553540433831351221 : Int) * 1099511627776 < ((1706842682535 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259080950026716025546360689610521101499017169046926211646628722838490640253154957810637626636642522305526447253505332434636780393288095974777130389902254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G030082F00AtanPositive.lo) = N3.frac (1706842682535) 1099511627776 := root129_rdn_cert (1706842682535 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706842682537 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100904110383449841293689833421910271687878911083232146884072933993369471747239105025388555310932627181665147490453002648158740187681312021545062045665087210190240871350271 rfl
  have hInt17 : (558827980787659264703128376157090758992379419513842609929029252586281931571509405419039710754309567637198373726920760929846053152381674627281517516980409588354425329462347 : Int) * 1099511627776 ≤ (1706842682537 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259080948045948866066525327451134659492781833457807534371480922637222195389109931411908567025054562171024527037198226352354422217370952456206850857810112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G030082F00AtanPositive.hi) = N3.frac (1706842682537) 1099511627776 := root129_rup_cert (1706842682537 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082F00AtanValue.lo = N3.frac (1706842682535) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082F00AtanValue.hi = N3.frac (1706842682537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706842682535 : Int) * 1099511627776 = (1706842682535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082F00AtanPositive.lo) = q11EdgeS000G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706842682537 : Int) * 1099511627776 = (1706842682537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082F00AtanPositive.hi) = q11EdgeS000G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082F00 : EV := ⟨⟨((76035149085 : Rat) / 274877906944), ((38017574543 : Rat) / 137438953472)⟩, ⟨((586371570417 : Rat) / 549755813888), ((1172743140835 : Rat) / 1099511627776)⟩, ⟨((1706842682535 : Rat) / 1099511627776), ((1706842682537 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082F00AtU_exact : edge q11EdgeS000G030082F00U q11EdgeS000G030082Y = q11EdgeS000G030082F00 := by
  refine q11Edge082_exact q11EdgeS000G030082F00U q11EdgeS000G030082Y q11EdgeS000G030082F00LogArgument q11EdgeS000G030082F00AtanArgument q11EdgeS000G030082F00LogValue q11EdgeS000G030082F00AtanValue q11EdgeS000G030082F00
    q11EdgeS000G030082F00LogArgument_exact q11EdgeS000G030082F00AtanArgument_exact q11EdgeS000G030082F00LogValue_exact q11EdgeS000G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F00U = N3.frac (23252731961234913549) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (23252731961234913549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23252731961234913549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082F00LogValue.lo = N3.frac (586371570417) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G030082F00LogValue.hi = N3.frac (1172743140835) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586371570417 : Int) * (549755813888 : Int) = (586371570417 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) = N3.frac (586371570417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172743140835 : Int) * (1099511627776 : Int) = (1172743140835 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) = N3.frac (1172743140835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082F00AtanValue.lo = N3.frac (1706842682535) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082F00AtanValue.hi = N3.frac (1706842682537) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586371570417 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36615756529 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (36615756529) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23252731961234913549 : Int) * (36615756529 : Int) * (4400454185762504184367677440000 : Int) = (851416372126674260684547311421 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (851416372126674260684547311421) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1706842682535 : Int) * (13751419330507825576148992 : Int) = (1143162532440242774953125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.lo) = N3.frac (1143162532440242774953125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((851416372126674260684547311421 : Int) * 13751419330507825576148992 + (1143162532440242774953125 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (1217228382507551948669547311421 : Int) * 4400454185762504184367677440000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.lo)) = N3.frac (1217228382507551948669547311421) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172743140835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73231513059 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (73231513059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23252731961234913549 : Int) * (73231513059 : Int) * (8800908371525008368735354880000 : Int) = (1702832744276601253330329536391 : Int) * 8004379534691005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (1702832744276601253330329536391) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1706842682537 : Int) * (13751419330507825576148992 : Int) = (1143162532441582280396875 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.hi) = N3.frac (1143162532441582280396875) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1702832744276601253330329536391 : Int) * 13751419330507825576148992 + (1143162532441582280396875 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (2434456765039213912784329536391 : Int) * 8800908371525008368735354880000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.hi)) = N3.frac (2434456765039213912784329536391) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (304140596340 : Int) * 4400454185762504184367677440000 ≤ (1217228382507551948669547311421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1368847449204039479183536029696 rfl
  have hInt80 : (1217228382507551948669547311421 : Int) * 1099511627776 < ((304140596340 : Int)+1) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3031606736558464705184141410303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.lo))) = N3.frac (304140596340) 1099511627776 := root129_rdn_cert (304140596340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((304140596344 : Int)-1) * 8800908371525008368735354880000 < (2434456765039213912784329536391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2844212111727795031128634556415 rfl
  have hInt84 : (2434456765039213912784329536391 : Int) * 1099511627776 ≤ (304140596344 : Int) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5956696259797213337606720323584 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.hi))) = N3.frac (304140596344) 1099511627776 := root129_rup_cert (304140596344 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082F00.g.lo = N3.frac (76035149085) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (304140596340 : Int) * 274877906944 = (76035149085 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.lo))) = q11EdgeS000G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082F00.g.hi = N3.frac (38017574543) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (304140596344 : Int) * 137438953472 = (38017574543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F00AtanValue.hi))) = q11EdgeS000G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082F00.l.lo = N3.frac (586371570417) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586371570417 : Int) * 549755813888 = (586371570417 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.lo) = q11EdgeS000G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082F00.l.hi = N3.frac (1172743140835) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172743140835 : Int) * 1099511627776 = (1172743140835 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F00LogValue.hi) = q11EdgeS000G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082F00.a.lo = N3.frac (1706842682535) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706842682535 : Int) * 1099511627776 = (1706842682535 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082F00AtanValue.lo = q11EdgeS000G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082F00.a.hi = N3.frac (1706842682537) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706842682537 : Int) * 1099511627776 = (1706842682537 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082F00AtanValue.hi = q11EdgeS000G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082F00_exact : edge (q11EdgeS000G030082X + frequencyEdge 0) q11EdgeS000G030082Y = q11EdgeS000G030082F00 := by
  rw [q11EdgeS000G030082F00U_exact]
  exact q11EdgeS000G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
