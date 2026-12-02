/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082F04U : Rat := ((34706576980001453833349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082F04LogArgument : Rat := ((1205598831915520277150188821525671406664555801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082F04AtanArgument : Rat := ((34706576980001453833349 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082F04U_exact : q11EdgeS002G036082X + frequencyEdge 4 = q11EdgeS002G036082F04U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 2 + (9 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (34706576980001453833349 : Int) * 5040134484344442005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G036082X + frequencyEdge 4) = N3.frac (34706576980001453833349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082F04U = N3.frac (34706576980001453833349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34706576980001453833349 : Int) * 5040134484344442005000 = (34706576980001453833349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X + frequencyEdge 4) = q11EdgeS002G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082F04LogArgument_exact : q11EdgeS002G036082F04U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082F04LogArgument := by
  have hBridge1 : q11EdgeS002G036082F04U = N3.frac (34706576980001453833349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34706576980001453833349 : Int) * (34706576980001453833349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (1204546485668766835558086321525671406664555801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082F04U * q11EdgeS002G036082F04U) = N3.frac (1204546485668766835558086321525671406664555801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04U ^ 2) = (q11EdgeS002G036082F04U * q11EdgeS002G036082F04U) := pow_two q11EdgeS002G036082F04U
  have hBridge8 : (q11EdgeS002G036082F04U ^ 2) = N3.frac (1204546485668766835558086321525671406664555801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1204546485668766835558086321525671406664555801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082F04U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082F04LogArgument = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 = (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082F04U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082F04AtanArgument_exact : q11EdgeS002G036082F04U / q11EdgeS002G036082Y = q11EdgeS002G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G036082F04U = N3.frac (34706576980001453833349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34706576980001453833349 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (34706576980001453833349 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082F04U / q11EdgeS002G036082Y) = N3.frac (34706576980001453833349) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082F04AtanArgument = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34706576980001453833349 : Int) * 1025839288950000000000 = (34706576980001453833349 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082F04U / q11EdgeS002G036082Y) = q11EdgeS002G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082F04LogK : Int := 6
def q11EdgeS002G036082F04LogDown : Rat := ((815339385317 : Rat) / 1099511627776)
def q11EdgeS002G036082F04LogUp : Rat := ((407669692659 : Rat) / 549755813888)
def q11EdgeS002G036082F04LogY : Rat := ((-284172242459 : Rat) / 1914851013093)
theorem q11EdgeS002G036082F04LogK_exact : logRed q11EdgeS002G036082F04LogArgument = q11EdgeS002G036082F04LogK := by
  have hBridge1 : q11EdgeS002G036082F04LogArgument = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10597504810460137823178367821212775912915799 : Int) * 1205598831915520277150188821525671406664555801 + (502946964585139987713399404762839818547544762 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082F04LogArgument.num = (1205598831915520277150188821525671406664555801 : Int) ∧ q11EdgeS002G036082F04LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-10597504810460137823178367821212775912915799) (502946964585139987713399404762839818547544762) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1205598831915520277150188821525671406664555801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1205598831915520277150188821525671406664555801 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1205598831915520277150188821525671406664555801 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1205598831915520277150188821525671406664555801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082F04LogArgument / pow2z (5 : Int)) = N3.frac (1205598831915520277150188821525671406664555801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (812894579848896457932666916313869440800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812894579848896457932666916313869440799999999 rfl
  have hInt41 : (4 : Int) * 812894579848896457932666916313869440800000000 < (1205598831915520277150188821525671406664555801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365218176350974999719898799321536456793667402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1205598831915520277150188821525671406664555801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G036082F04LogDown_exact : rdn (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK) = q11EdgeS002G036082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogArgument = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625789159697792915865333832627738881600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205598831915520277150188821525671406664555801 : Int) * 1 * (1625789159697792915865333832627738881600000000 : Int) = (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK) = N3.frac (1205598831915520277150188821525671406664555801) (1625789159697792915865333832627738881600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1625789159697792915865333832627738881600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815339385317 : Int) * 1625789159697792915865333832627738881600000000 ≤ (1205598831915520277150188821525671406664555801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1237494544140385337745737505720362094293528576 rfl
  have hInt18 : (1205598831915520277150188821525671406664555801 : Int) * 1099511627776 < ((815339385317 : Int)+1) * 1625789159697792915865333832627738881600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388294615557407578119596326907376787306471423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK)) = N3.frac (815339385317) 1099511627776 := root129_rdn_cert (815339385317 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F04LogDown = N3.frac (815339385317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815339385317 : Int) * 1099511627776 = (815339385317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK)) = q11EdgeS002G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F04LogUp_exact : rup (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK) = q11EdgeS002G036082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogArgument = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625789159697792915865333832627738881600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205598831915520277150188821525671406664555801 : Int) * 1 * (1625789159697792915865333832627738881600000000 : Int) = (1205598831915520277150188821525671406664555801 : Int) * 25402955620278014310395841134808420025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK) = N3.frac (1205598831915520277150188821525671406664555801) (1625789159697792915865333832627738881600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1625789159697792915865333832627738881600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815339385318 : Int)-1) * 1625789159697792915865333832627738881600000000 < (1205598831915520277150188821525671406664555801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237494544140385337745737505720362094293528575 rfl
  have hInt18 : (1205598831915520277150188821525671406664555801 : Int) * 1099511627776 ≤ (815339385318 : Int) * 1625789159697792915865333832627738881600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388294615557407578119596326907376787306471424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK)) = N3.frac (815339385318) 1099511627776 := root129_rup_cert (815339385318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F04LogUp = N3.frac (407669692659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815339385318 : Int) * 549755813888 = (407669692659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082F04LogArgument / pow2z q11EdgeS002G036082F04LogK)) = q11EdgeS002G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F04LogY_exact : logCoordinate q11EdgeS002G036082F04LogDown = q11EdgeS002G036082F04LogY := by
  have hBridge1 : q11EdgeS002G036082F04LogDown = N3.frac (815339385317) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815339385317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284172242459 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082F04LogDown - (1 : Rat)) = N3.frac (-284172242459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815339385317 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914851013093 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082F04LogDown + (1 : Rat)) = N3.frac (1914851013093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284172242459 : Int) * 1099511627776 * (1914851013093 : Int) = (-284172242459 : Int) * 1099511627776 * (1914851013093 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082F04LogDown - (1 : Rat)) / (q11EdgeS002G036082F04LogDown + (1 : Rat))) = N3.frac (-284172242459) (1914851013093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082F04LogDown = ((q11EdgeS002G036082F04LogDown - (1 : Rat)) / (q11EdgeS002G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082F04LogDown = N3.frac (-284172242459) (1914851013093) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt23 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284172242459 : Int) * 1914851013093 = (-284172242459 : Int) * 1914851013093 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082F04LogDown = q11EdgeS002G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082F04LogH0 : Rat := ((36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684 : Rat) / 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695)
def q11EdgeS002G036082F04LogH1 : Rat := ((3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069 : Rat) / 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055)
def q11EdgeS002G036082F04LogH2 : Rat := ((550932944338061341086598452171729419053628398121693321021421586873511144864 : Rat) / 2711269090029935778900648509056175979122712487729740832292606221780118059695)
def q11EdgeS002G036082F04LogH3 : Rat := ((150466818003468347789288951621436001294627796119495 : Rat) / 1035215296979203176088272887090852643628167583428477)
def q11EdgeS002G036082F04LogH4 : Rat := ((4562220355137084796999252 : Rat) / 40333198425776173031693139)
def q11EdgeS002G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F04LogP1 : Rat := ((80753863384176682366681 : Rat) / 3666654402343288457426649)
def q11EdgeS002G036082F04LogP2 : Rat := ((6521186451470271498858669751675703999338955761 : Rat) / 13444354506223417871276271260920164202963215369201)
def q11EdgeS002G036082F04LogP3 : Rat := ((526610999804774229212035768771324976796701909781223778787372639399241 : Rat) / 49295801636907923252739063801021381438594772504177106041683749486911237449)
def q11EdgeS002G036082F04LogP4 : Rat := ((42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121 : Rat) / 180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401)
def q11EdgeS002G036082F04LogP5 : Rat := ((3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401 : Rat) / 662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249)
def q11EdgeS002G036082F04LogP6 : Rat := ((277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081 : Rat) / 2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601)
theorem q11EdgeS002G036082F04LogH6_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 6 0 = q11EdgeS002G036082F04LogH6 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082F04LogH5_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 5 1 = q11EdgeS002G036082F04LogH5 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3666654402343288457426649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH6)) = q11EdgeS002G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 5 0 q11EdgeS002G036082F04LogH6 q11EdgeS002G036082F04LogH5 q11EdgeS002G036082F04LogH6_exact hBridge32
theorem q11EdgeS002G036082F04LogH4_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 4 2 = q11EdgeS002G036082F04LogH4 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH4 = N3.frac (4562220355137084796999252) (40333198425776173031693139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (1 : Int) * (40333198425776173031693139 : Int) = (80753863384176682366681 : Int) * 3666654402343288457426649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH5) = N3.frac (80753863384176682366681) (40333198425776173031693139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40333198425776173031693139 + (80753863384176682366681 : Int) * 9) * (40333198425776173031693139 : Int) = (4562220355137084796999252 : Int) * 9 * 40333198425776173031693139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH5)) = N3.frac (4562220355137084796999252) (40333198425776173031693139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4562220355137084796999252 : Int) * 40333198425776173031693139 = (4562220355137084796999252 : Int) * 40333198425776173031693139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH5)) = q11EdgeS002G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 4 1 q11EdgeS002G036082F04LogH5 q11EdgeS002G036082F04LogH4 q11EdgeS002G036082F04LogH5_exact hBridge32
theorem q11EdgeS002G036082F04LogH3_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 3 3 = q11EdgeS002G036082F04LogH3 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH3 = N3.frac (150466818003468347789288951621436001294627796119495) (1035215296979203176088272887090852643628167583428477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH4 = N3.frac (4562220355137084796999252) (40333198425776173031693139) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40333198425776173031693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147887899568457596584038983870121806232595369061211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (4562220355137084796999252 : Int) * (147887899568457596584038983870121806232595369061211 : Int) = (368416919287250172178566821616313580290346722612 : Int) * 3666654402343288457426649 * 40333198425776173031693139 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH4) = N3.frac (368416919287250172178566821616313580290346722612) (147887899568457596584038983870121806232595369061211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147887899568457596584038983870121806232595369061211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035215296979203176088272887090852643628167583428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147887899568457596584038983870121806232595369061211 + (368416919287250172178566821616313580290346722612 : Int) * 7) * (1035215296979203176088272887090852643628167583428477 : Int) = (150466818003468347789288951621436001294627796119495 : Int) * 7 * 147887899568457596584038983870121806232595369061211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH4)) = N3.frac (150466818003468347789288951621436001294627796119495) (1035215296979203176088272887090852643628167583428477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035215296979203176088272887090852643628167583428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035215296979203176088272887090852643628167583428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150466818003468347789288951621436001294627796119495 : Int) * 1035215296979203176088272887090852643628167583428477 = (150466818003468347789288951621436001294627796119495 : Int) * 1035215296979203176088272887090852643628167583428477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH4)) = q11EdgeS002G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 3 2 q11EdgeS002G036082F04LogH4 q11EdgeS002G036082F04LogH3 q11EdgeS002G036082F04LogH4_exact hBridge32
theorem q11EdgeS002G036082F04LogH2_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 2 4 = q11EdgeS002G036082F04LogH2 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH2 = N3.frac (550932944338061341086598452171729419053628398121693321021421586873511144864) (2711269090029935778900648509056175979122712487729740832292606221780118059695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH3 = N3.frac (150466818003468347789288951621436001294627796119495) (1035215296979203176088272887090852643628167583428477) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1035215296979203176088272887090852643628167583428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (542253818005987155780129701811235195824542497545948166458521244356023611939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (150466818003468347789288951621436001294627796119495 : Int) * (542253818005987155780129701811235195824542497545948166458521244356023611939 : Int) = (1735825266414837061293750072098844645817180115149030912580068503497506585 : Int) * 3666654402343288457426649 * 1035215296979203176088272887090852643628167583428477 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH3) = N3.frac (1735825266414837061293750072098844645817180115149030912580068503497506585) (542253818005987155780129701811235195824542497545948166458521244356023611939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542253818005987155780129701811235195824542497545948166458521244356023611939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2711269090029935778900648509056175979122712487729740832292606221780118059695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 542253818005987155780129701811235195824542497545948166458521244356023611939 + (1735825266414837061293750072098844645817180115149030912580068503497506585 : Int) * 5) * (2711269090029935778900648509056175979122712487729740832292606221780118059695 : Int) = (550932944338061341086598452171729419053628398121693321021421586873511144864 : Int) * 5 * 542253818005987155780129701811235195824542497545948166458521244356023611939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH3)) = N3.frac (550932944338061341086598452171729419053628398121693321021421586873511144864) (2711269090029935778900648509056175979122712487729740832292606221780118059695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2711269090029935778900648509056175979122712487729740832292606221780118059695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2711269090029935778900648509056175979122712487729740832292606221780118059695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (550932944338061341086598452171729419053628398121693321021421586873511144864 : Int) * 2711269090029935778900648509056175979122712487729740832292606221780118059695 = (550932944338061341086598452171729419053628398121693321021421586873511144864 : Int) * 2711269090029935778900648509056175979122712487729740832292606221780118059695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH3)) = q11EdgeS002G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 2 3 q11EdgeS002G036082F04LogH3 q11EdgeS002G036082F04LogH2 q11EdgeS002G036082F04LogH3_exact hBridge32
theorem q11EdgeS002G036082F04LogH1_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 1 5 = q11EdgeS002G036082F04LogH1 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH1 = N3.frac (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069) (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH2 = N3.frac (550932944338061341086598452171729419053628398121693321021421586873511144864) (2711269090029935778900648509056175979122712487729740832292606221780118059695) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2711269090029935778900648509056175979122712487729740832292606221780118059695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (550932944338061341086598452171729419053628398121693321021421586873511144864 : Int) * (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) = (44489963720918021986007177836632228611972006769421132933149585834857342135016763852238801357876384 : Int) * 3666654402343288457426649 * 2711269090029935778900648509056175979122712487729740832292606221780118059695 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH2) = N3.frac (44489963720918021986007177836632228611972006769421132933149585834857342135016763852238801357876384) (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 + (44489963720918021986007177836632228611972006769421132933149585834857342135016763852238801357876384 : Int) * 3) * (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) = (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069 : Int) * 3 * 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH2)) = N3.frac (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069) (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069 : Int) * 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 = (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069 : Int) * 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH2)) = q11EdgeS002G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 1 4 q11EdgeS002G036082F04LogH2 q11EdgeS002G036082F04LogH1 q11EdgeS002G036082F04LogH2_exact hBridge32
theorem q11EdgeS002G036082F04LogH0_exact : hsum (q11EdgeS002G036082F04LogY ^ 2) 0 6 = q11EdgeS002G036082F04LogH0 := by
  have hBridge1 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt2 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge6 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge8 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F04LogH0 = N3.frac (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684) (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F04LogH1 = N3.frac (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069) (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055) := rfl
  have hInt19 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80753863384176682366681 : Int) * (3358252212019433261675438031078513352692765941852232405576125812050753648268575164284504144913147069 : Int) * (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) = (271191840339026460315175142573109361027789735963504081546186588088543052756304247101631990724443541531863830507342738407989 : Int) * 3666654402343288457426649 * 9941286744895545719068292559725643372242381805248433817928928678647688918400675201296796030665812055 := rfl
  have hBridge23 : ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH1) = N3.frac (271191840339026460315175142573109361027789735963504081546186588088543052756304247101631990724443541531863830507342738407989) (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 + (271191840339026460315175142573109361027789735963504081546186588088543052756304247101631990724443541531863830507342738407989 : Int) * 1) * (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) = (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684 : Int) * 1 * 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH1)) = N3.frac (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684) (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684 : Int) * 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 = (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684 : Int) * 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F04LogY ^ 2) * q11EdgeS002G036082F04LogH1)) = q11EdgeS002G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 0 5 q11EdgeS002G036082F04LogH1 q11EdgeS002G036082F04LogH0 q11EdgeS002G036082F04LogH1_exact hBridge32
theorem q11EdgeS002G036082F04LogP0_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F04LogP0 := by
  have hBridge1 : q11EdgeS002G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082F04LogP1_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F04LogP1 := by
  have hBridge1 : q11EdgeS002G036082F04LogP1 = N3.frac (80753863384176682366681) (3666654402343288457426649) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80753863384176682366681 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP0 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80753863384176682366681 : Int) * 3666654402343288457426649 = (80753863384176682366681 : Int) * 3666654402343288457426649 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP0 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 0 q11EdgeS002G036082F04LogP0 q11EdgeS002G036082F04LogP1 q11EdgeS002G036082F04LogP0_exact hBridge19
theorem q11EdgeS002G036082F04LogP2_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F04LogP2 := by
  have hBridge1 : q11EdgeS002G036082F04LogP2 = N3.frac (6521186451470271498858669751675703999338955761) (13444354506223417871276271260920164202963215369201) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP1 = N3.frac (80753863384176682366681) (3666654402343288457426649) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13444354506223417871276271260920164202963215369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80753863384176682366681 : Int) * (80753863384176682366681 : Int) * (13444354506223417871276271260920164202963215369201 : Int) = (6521186451470271498858669751675703999338955761 : Int) * 3666654402343288457426649 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP1 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (6521186451470271498858669751675703999338955761) (13444354506223417871276271260920164202963215369201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13444354506223417871276271260920164202963215369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13444354506223417871276271260920164202963215369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6521186451470271498858669751675703999338955761 : Int) * 13444354506223417871276271260920164202963215369201 = (6521186451470271498858669751675703999338955761 : Int) * 13444354506223417871276271260920164202963215369201 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP1 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 1 q11EdgeS002G036082F04LogP1 q11EdgeS002G036082F04LogP2 q11EdgeS002G036082F04LogP1_exact hBridge19
theorem q11EdgeS002G036082F04LogP3_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F04LogP3 := by
  have hBridge1 : q11EdgeS002G036082F04LogP3 = N3.frac (526610999804774229212035768771324976796701909781223778787372639399241) (49295801636907923252739063801021381438594772504177106041683749486911237449) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP2 = N3.frac (6521186451470271498858669751675703999338955761) (13444354506223417871276271260920164202963215369201) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (13444354506223417871276271260920164202963215369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49295801636907923252739063801021381438594772504177106041683749486911237449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6521186451470271498858669751675703999338955761 : Int) * (80753863384176682366681 : Int) * (49295801636907923252739063801021381438594772504177106041683749486911237449 : Int) = (526610999804774229212035768771324976796701909781223778787372639399241 : Int) * 13444354506223417871276271260920164202963215369201 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP2 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (526610999804774229212035768771324976796701909781223778787372639399241) (49295801636907923252739063801021381438594772504177106041683749486911237449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49295801636907923252739063801021381438594772504177106041683749486911237449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49295801636907923252739063801021381438594772504177106041683749486911237449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (526610999804774229212035768771324976796701909781223778787372639399241 : Int) * 49295801636907923252739063801021381438594772504177106041683749486911237449 = (526610999804774229212035768771324976796701909781223778787372639399241 : Int) * 49295801636907923252739063801021381438594772504177106041683749486911237449 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP2 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 2 q11EdgeS002G036082F04LogP2 q11EdgeS002G036082F04LogP3 q11EdgeS002G036082F04LogP2_exact hBridge19
theorem q11EdgeS002G036082F04LogP4_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F04LogP4 := by
  have hBridge1 : q11EdgeS002G036082F04LogP4 = N3.frac (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121) (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP3 = N3.frac (526610999804774229212035768771324976796701909781223778787372639399241) (49295801636907923252739063801021381438594772504177106041683749486911237449) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (49295801636907923252739063801021381438594772504177106041683749486911237449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (526610999804774229212035768771324976796701909781223778787372639399241 : Int) * (80753863384176682366681 : Int) * (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 : Int) = (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121 : Int) * 49295801636907923252739063801021381438594772504177106041683749486911237449 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP3 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121) (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121 : Int) * 180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 = (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121 : Int) * 180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP3 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 3 q11EdgeS002G036082F04LogP3 q11EdgeS002G036082F04LogP4 q11EdgeS002G036082F04LogP3_exact hBridge19
theorem q11EdgeS002G036082F04LogP5_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F04LogP5 := by
  have hBridge1 : q11EdgeS002G036082F04LogP5 = N3.frac (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401) (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP4 = N3.frac (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121) (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42525872734839431654518393579661050758304378932633447064143146466518430549498467485915089121 : Int) * (80753863384176682366681 : Int) * (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 : Int) = (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401 : Int) * 180750668089009922164878046540466243131679669186335160325980521429957980334557730932669018739378401 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP4 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401) (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401 : Int) * 662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 = (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401 : Int) * 662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP4 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 4 q11EdgeS002G036082F04LogP4 q11EdgeS002G036082F04LogP5 q11EdgeS002G036082F04LogP4_exact hBridge19
theorem q11EdgeS002G036082F04LogP6_exact : (q11EdgeS002G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F04LogP6 := by
  have hBridge1 : q11EdgeS002G036082F04LogP6 = N3.frac (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081) (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601) := rfl
  have hBridge2 : q11EdgeS002G036082F04LogP5 = N3.frac (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401) (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249) := rfl
  have hBridge3 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hInt4 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge8 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge10 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge9.trans hBridge8
  have hInt11 : (662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3434128517122107492845149882194332471286902169768621610951195048868283613043361791910744171654412651442907315977401 : Int) * (80753863384176682366681 : Int) * (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 : Int) = (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081 : Int) * 662750232875058776954639905767940499982949423019684117475767675719244943300400508978859232750818144449808802594554312408249 * 3666654402343288457426649 := rfl
  have hBridge15 : (q11EdgeS002G036082F04LogP5 * (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081) (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081 : Int) * 2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 = (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081 : Int) * 2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 := rfl
  have hBridge19 : (q11EdgeS002G036082F04LogP5 * (q11EdgeS002G036082F04LogY ^ 2)) = q11EdgeS002G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04LogY ^ 2) 5 q11EdgeS002G036082F04LogP5 q11EdgeS002G036082F04LogP6 q11EdgeS002G036082F04LogP5_exact hBridge19
def q11EdgeS002G036082F04LogPositive : QI := ⟨((4243967711537 : Rat) / 1099511627776), ((4243967711615 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F04LogPositive_exact : logPos q11EdgeS002G036082F04LogArgument q11EdgeS002G036082F04LogK = q11EdgeS002G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082F04LogArgument q11EdgeS002G036082F04LogK q11EdgeS002G036082F04LogDown q11EdgeS002G036082F04LogUp q11EdgeS002G036082F04LogY q11EdgeS002G036082F04LogH0 q11EdgeS002G036082F04LogP6 q11EdgeS002G036082F04LogPositive
    q11EdgeS002G036082F04LogDown_exact q11EdgeS002G036082F04LogUp_exact q11EdgeS002G036082F04LogY_exact q11EdgeS002G036082F04LogH0_exact q11EdgeS002G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04LogDown = N3.frac (815339385317) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F04LogUp = N3.frac (407669692659) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082F04LogY = N3.frac (-284172242459) (1914851013093) := rfl
  have hBridge7 : q11EdgeS002G036082F04LogH0 = N3.frac (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684) (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695) := rfl
  have hBridge8 : q11EdgeS002G036082F04LogP6 = N3.frac (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081) (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815339385317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815339385316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914851013093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914851013092 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284172242459 : Int) * 1 < (0 : Int) * 1914851013093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284172242458 rfl
  have hBridge16 : q11EdgeS002G036082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082F04LogY) = N3.frac (284172242459) (1914851013093) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284172242459) (1914851013093))
  have hInt18 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284172242459 : Int) * (36722454648467259192820369959809836860090008002046130542713408752647014934278332240938889792019441486271347973207829920861684 : Int) * (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) = (-10435502286053869592065346804253161045738733014520703176686720047807580285946336179762242995780028809278464816107173680268341247851040956 : Int) * 1914851013093 * 36451262808128232732505194817236727499062218266082626461167222164558471881522027993837257801294997944739484142700487182453695 := rfl
  have hBridge22 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0) = N3.frac (-10435502286053869592065346804253161045738733014520703176686720047807580285946336179762242995780028809278464816107173680268341247851040956) (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10435502286053869592065346804253161045738733014520703176686720047807580285946336179762242995780028809278464816107173680268341247851040956 : Int) * (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) = (-20871004572107739184130693608506322091477466029041406353373440095615160571892672359524485991560057618556929632214347360536682495702081912 : Int) * 1 * 69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) = N3.frac (-20871004572107739184130693608506322091477466029041406353373440095615160571892672359524485991560057618556929632214347360536682495702081912) (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4653233603517782051096111532007363719011056670807829054667632871147310017407777273386017569616670537118947104680734058062584228194910883103905905144613592379893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284172242459 : Int) * (277319145115383923277271838036627182880815863488660381813854437384240598667088856411436501922026003836741576412707081979523200693391376081 : Int) * (4653233603517782051096111532007363719011056670807829054667632871147310017407777273386017569616670537118947104680734058062584228194910883103905905144613592379893 : Int) = (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 1914851013093 * 2430076059025373885632297890239860669107184282321426182106701706202866216793708699478961844727669726834916853181353379118858039289585756116460027601 := rfl
  have hBridge32 : ((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) = N3.frac (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179) (4653233603517782051096111532007363719011056670807829054667632871147310017407777273386017569616670537118947104680734058062584228194910883103905905144613592379893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914851013093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284172242459 : Int) * (-284172242459 : Int) * (3666654402343288457426649 : Int) = (80753863384176682366681 : Int) * 1914851013093 * 1914851013093 := rfl
  have hBridge37 : (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) = N3.frac (80753863384176682366681) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082F04LogY ^ 2) = (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogY) := pow_two q11EdgeS002G036082F04LogY
  have hBridge39 : (q11EdgeS002G036082F04LogY ^ 2) = N3.frac (80753863384176682366681) (3666654402343288457426649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3666654402343288457426649 - (80753863384176682366681 : Int) * 1) * (3666654402343288457426649 : Int) = (3585900538959111775059968 : Int) * 1 * 3666654402343288457426649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2)) = N3.frac (3585900538959111775059968) (3666654402343288457426649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4653233603517782051096111532007363719011056670807829054667632871147310017407777273386017569616670537118947104680734058062584228194910883103905905144613592379893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3666654402343288457426649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4550751463266715596195974565325740846988550425073511446441862090841093508936455924333535310199247520485550929296323792130396636015743686989782872054476597886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3585900538959111775059968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 3666654402343288457426649 * (4550751463266715596195974565325740846988550425073511446441862090841093508936455924333535310199247520485550929296323792130396636015743686989782872054476597886976 : Int) = (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 4653233603517782051096111532007363719011056670807829054667632871147310017407777273386017569616670537118947104680734058062584228194910883103905905144613592379893 * (3585900538959111775059968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))) = N3.frac (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179) (4550751463266715596195974565325740846988550425073511446441862090841093508936455924333535310199247520485550929296323792130396636015743686989782872054476597886976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4550751463266715596195974565325740846988550425073511446441862090841093508936455924333535310199247520485550929296323792130396636015743686989782872054476597886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * (2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 : Int) = (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 1 * 4550751463266715596195974565325740846988550425073511446441862090841093508936455924333535310199247520485550929296323792130396636015743686989782872054476597886976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2)))) = N3.frac (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179) (2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G036082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G036082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407669692659 : Int) * 1099511627776 - (815339385317 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815339385317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815339385317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815339385317 : Int) = (1 : Int) * 1099511627776 * (815339385317 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) / q11EdgeS002G036082F04LogDown) = N3.frac (1) (815339385317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20871004572107739184130693608506322091477466029041406353373440095615160571892672359524485991560057618556929632214347360536682495702081912 : Int) * 2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 - (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635) * (125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840 : Int) = (-37420673276203966172322280165385465088572801789795790984064948615328782736146333083725055663392078248195813123795783325188367761030135466107090250204815311324253 : Int) * 69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 * 2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) = N3.frac (-37420673276203966172322280165385465088572801789795790984064948615328782736146333083725055663392078248195813123795783325188367761030135466107090250204815311324253) (125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37420673276203966172322280165385465088572801789795790984064948615328782736146333083725055663392078248195813123795783325188367761030135466107090250204815311324253 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840) * (11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000 : Int) = (46066810307077120909923415815195708093073389594977662938378212810061373944544112084482919985272594737674936637282905599162674021254910856022107567084209754713078407754474990643 : Int) * 125145665239834678895389300546457873292185136689521564777151207498130071495752537919172221030479306813352650555648904283585907490432951392219028981498106441891840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogK : Rat) * L2.lo)) = N3.frac (46066810307077120909923415815195708093073389594977662938378212810061373944544112084482919985272594737674936637282905599162674021254910856022107567084209754713078407754474990643) (11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20871004572107739184130693608506322091477466029041406353373440095615160571892672359524485991560057618556929632214347360536682495702081912 : Int) * 2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 + (78806403344251485776419546642596998336197339659033043617914157385687453150015286727847770284668793074797391504877672348831456660658131042669585223179 : Int) * 69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635) * (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) = (-12473557755845087268151538909993104985962377324271361207190437939119408474573571079074458041109607838960748628522690086550607934219558411144898611837053645591521 : Int) * 69798737516663538522893255967671080630387260854248207119612344785089394241368409170795179461378744501837754040608236462186119004311228635 * 2275375731633357798097987282662870423494275212536755723220931045420546754468227962166767655099623760242775464648161896065198318007871843494891436027238298943488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) = N3.frac (-12473557755845087268151538909993104985962377324271361207190437939119408474573571079074458041109607838960748628522690086550607934219558411144898611837053645591521) (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815339385317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12473557755845087268151538909993104985962377324271361207190437939119408474573571079074458041109607838960748628522690086550607934219558411144898611837053645591521 : Int) * 815339385317 + (1 : Int) * 41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280) * (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) = (-12473557755793924252482434585215895354955639553674242512929699025456198766874399222570457520972884762847498904327714860438180545367791094359630420264931410547681 : Int) * 41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 * 815339385317 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) / q11EdgeS002G036082F04LogDown)) = N3.frac (-12473557755793924252482434585215895354955639553674242512929699025456198766874399222570457520972884762847498904327714860438180545367791094359630420264931410547681) (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12473557755793924252482434585215895354955639553674242512929699025456198766874399222570457520972884762847498904327714860438180545367791094359630420264931410547681 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280) * (3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000 : Int) = (15355603435972823612469495360677189356203188724882913895217822110313621148329700196329437465483980248250665452663139177965480256823684363885628035131503488719136976203427388399 : Int) * 41715221746611559631796433515485957764061712229840521592383735832710023831917512639724073676826435604450883518549634761195302496810983797406342993832702147297280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) / q11EdgeS002G036082F04LogDown)) + ((q11EdgeS002G036082F04LogK : Rat) * L2.hi)) = N3.frac (15355603435972823612469495360677189356203188724882913895217822110313621148329700196329437465483980248250665452663139177965480256823684363885628035131503488719136976203427388399) (3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243967711537 : Int) * 11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000 ≤ (46066810307077120909923415815195708093073389594977662938378212810061373944544112084482919985272594737674936637282905599162674021254910856022107567084209754713078407754474990643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5620544325331900939581586200855205959772002823215893082224745999630121793264973063634419789770151015668285520770420227684697385771787769141674306476865738041057910167298899968 rfl
  have hInt115 : (46066810307077120909923415815195708093073389594977662938378212810061373944544112084482919985272594737674936637282905599162674021254910856022107567084209754713078407754474990643 : Int) * 1099511627776 < ((4243967711537 : Int)+1) * 11934820674880473985232286505361354188173783940269619443621750593007094525885824005048009970710688287101044707837000301703062771838469638082411668920336384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6314276349548573045650700304506148228401781117053726361397004593376972732620850941413590180940537271432759187066580074018365386066681868940737362443470645958942089832701100031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogK : Rat) * L2.lo))) = N3.frac (4243967711537) 1099511627776 := root129_rdn_cert (4243967711537 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243967711615 : Int)-1) * 3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000 < (15355603435972823612469495360677189356203188724882913895217822110313621148329700196329437465483980248250665452663139177965480256823684363885628035131503488719136976203427388399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3904460219288191701043531999539994319968861169649373129544218034751410076796148153459293385823700763622904379872116206364461837382176636123045209273295395341024328805068570623 rfl
  have hInt119 : (15355603435972823612469495360677189356203188724882913895217822110313621148329700196329437465483980248250665452663139177965480256823684363885628035131503488719136976203427388399 : Int) * 1099511627776 ≤ (4243967711615 : Int) * 3978273558293491328410762168453784729391261313423206481207250197669031508628608001682669990236896095700348235945666767234354257279489879360803889640112128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73813339005299627367230168913790409422400143773833351663032162917621431832459848223376604413195332077443856073550560869892419897313243237758680366816732658975671194931429376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) / q11EdgeS002G036082F04LogDown)) + ((q11EdgeS002G036082F04LogK : Rat) * L2.hi))) = N3.frac (4243967711615) 1099511627776 := root129_rup_cert (4243967711615 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082F04LogPositive.lo = N3.frac (4243967711537) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082F04LogPositive.hi = N3.frac (4243967711615) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243967711537 : Int) * 1099511627776 = (4243967711537 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogK : Rat) * L2.lo))) = q11EdgeS002G036082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243967711615 : Int) * 1099511627776 = (4243967711615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082F04LogY * q11EdgeS002G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F04LogY) * q11EdgeS002G036082F04LogP6) / ((1 : Rat) - (q11EdgeS002G036082F04LogY ^ 2))))) + ((q11EdgeS002G036082F04LogUp - q11EdgeS002G036082F04LogDown) / q11EdgeS002G036082F04LogDown)) + ((q11EdgeS002G036082F04LogK : Rat) * L2.hi))) = q11EdgeS002G036082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082F04LogValue : QI := ⟨((4243967711537 : Rat) / 1099511627776), ((4243967711615 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F04LogValue_exact : logI q11EdgeS002G036082F04LogArgument = q11EdgeS002G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082F04LogArgument q11EdgeS002G036082F04LogK q11EdgeS002G036082F04LogPositive q11EdgeS002G036082F04LogValue q11EdgeS002G036082F04LogK_exact q11EdgeS002G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04LogArgument = N3.frac (1205598831915520277150188821525671406664555801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (1205598831915520277150188821525671406664555801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205598831915520277150188821525671406664555800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F04LogPositive.lo = N3.frac (4243967711537) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082F04LogPositive.hi = N3.frac (4243967711615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082F04LogValue.lo = N3.frac (4243967711537) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082F04LogValue.hi = N3.frac (4243967711615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4243967711537 : Int) * 1099511627776 = (4243967711537 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082F04LogPositive.lo = q11EdgeS002G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4243967711615 : Int) * 1099511627776 = (4243967711615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082F04LogPositive.hi = q11EdgeS002G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082F04AtanMagnitude : Rat := ((34706576980001453833349 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082F04AtanReduced : Rat := ((1025839288950000000000 : Rat) / 34706576980001453833349)
def q11EdgeS002G036082F04AtanRatio : Rat := ((1025839288950000000000 : Rat) / 34706576980001453833349)
def q11EdgeS002G036082F04AtanDown : Rat := ((4062350441 : Rat) / 137438953472)
def q11EdgeS002G036082F04AtanUp : Rat := ((32498803529 : Rat) / 1099511627776)
def q11EdgeS002G036082F04AtanIndex : Nat := 0
theorem q11EdgeS002G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082F04AtanArgument = q11EdgeS002G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082F04AtanArgument = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (34706576980001453833349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34706576980001453833349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082F04AtanMagnitude = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34706576980001453833349 : Int) * 1025839288950000000000 = (34706576980001453833349 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082F04AtanArgument = q11EdgeS002G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082F04AtanMagnitude = q11EdgeS002G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G036082F04AtanMagnitude = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (34706576980001453833349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33680737691051453833348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (34706576980001453833349 : Int) = (1025839288950000000000 : Int) * 1 * (34706576980001453833349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082F04AtanMagnitude) = N3.frac (1025839288950000000000) (34706576980001453833349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082F04AtanReduced = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hInt14 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 34706576980001453833349 = (1025839288950000000000 : Int) * 34706576980001453833349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082F04AtanMagnitude) = q11EdgeS002G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082F04AtanIndex_exact : atIdx q11EdgeS002G036082F04AtanReduced = q11EdgeS002G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G036082F04AtanReduced = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34706576980001453833349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34706576980001453833348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1025839288950000000000 : Int) * 8 < (1 : Int) * 34706576980001453833349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26499862668401453833348 rfl
  have hBridge13 : q11EdgeS002G036082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082F04AtanIndex]
theorem q11EdgeS002G036082F04AtanRatio_exact : (q11EdgeS002G036082F04AtanReduced - (q11EdgeS002G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082F04AtanReduced * ((q11EdgeS002G036082F04AtanIndex : Rat) / 4)) = q11EdgeS002G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G036082F04AtanReduced = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 1 - (0 : Int) * 34706576980001453833349) * (34706576980001453833349 : Int) = (1025839288950000000000 : Int) * 34706576980001453833349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082F04AtanReduced - ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1025839288950000000000) (34706576980001453833349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34706576980001453833349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082F04AtanReduced * ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082F04AtanReduced * ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1025839288950000000000 : Int) * 1 * (34706576980001453833349 : Int) = (1025839288950000000000 : Int) * 34706576980001453833349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F04AtanReduced - ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F04AtanReduced * ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1025839288950000000000) (34706576980001453833349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082F04AtanRatio = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hInt35 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34706576980001453833349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1025839288950000000000 : Int) * 34706576980001453833349 = (1025839288950000000000 : Int) * 34706576980001453833349 := rfl
  have hBridge38 : ((q11EdgeS002G036082F04AtanReduced - ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F04AtanReduced * ((q11EdgeS002G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082F04AtanDown_exact : rdn q11EdgeS002G036082F04AtanRatio = q11EdgeS002G036082F04AtanDown := by
  have hBridge1 : q11EdgeS002G036082F04AtanRatio = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hInt2 : 0 < (34706576980001453833349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32498803528 : Int) * 34706576980001453833349 ≤ (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27514076590828394744728 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 < ((32498803528 : Int)+1) * 34706576980001453833349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7192500389173059088620 rfl
  have hBridge5 : (rdn q11EdgeS002G036082F04AtanRatio) = N3.frac (32498803528) 1099511627776 := root129_rdn_cert (32498803528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32498803528 : Int) * 137438953472 = (4062350441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082F04AtanRatio) = q11EdgeS002G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082F04AtanUp_exact : rup q11EdgeS002G036082F04AtanRatio = q11EdgeS002G036082F04AtanUp := by
  have hBridge1 : q11EdgeS002G036082F04AtanRatio = N3.frac (1025839288950000000000) (34706576980001453833349) := rfl
  have hInt2 : 0 < (34706576980001453833349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32498803529 : Int)-1) * 34706576980001453833349 < (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27514076590828394744727 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 ≤ (32498803529 : Int) * 34706576980001453833349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7192500389173059088621 rfl
  have hBridge5 : (rup q11EdgeS002G036082F04AtanRatio) = N3.frac (32498803529) 1099511627776 := root129_rup_cert (32498803529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F04AtanUp = N3.frac (32498803529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32498803529 : Int) * 1099511627776 = (32498803529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082F04AtanRatio) = q11EdgeS002G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082F04AtanH0 : Rat := ((8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G036082F04AtanH1 : Rat := ((146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G036082F04AtanH2 : Rat := ((4667898002546298257488323189156649476657112111152752283505799002058677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G036082F04AtanH3 : Rat := ((35300394571168822582538634963446226969893691679 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G036082F04AtanH4 : Rat := ((207635601026314953352295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F04AtanP1 : Rat := ((16502691105492894481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G036082F04AtanP2 : Rat := ((272338813723314291759847527979400259361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G036082F04AtanP3 : Rat := ((4494323318912224991990919271578739907334007153434005486641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G036082F04AtanP4 : Rat := ((74168429460222080810808678325838143686947145172241116098453768530394068128321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G036082F04AtanP5 : Rat := ((1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G036082F04AtanP6 : Rat := ((20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G036082F04AtanH6_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 6 0 = q11EdgeS002G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082F04AtanH5_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 5 1 = q11EdgeS002G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16502691105492894481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH6)) = q11EdgeS002G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 5 0 q11EdgeS002G036082F04AtanH6 q11EdgeS002G036082F04AtanH5 q11EdgeS002G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_278c56e1499815c0 : q11EdgeS002G036082F04AtanH4 = N3.frac (207635601026314953352295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanH4_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 4 2 = q11EdgeS002G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH4 = N3.frac (207635601026314953352295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_278c56e1499815c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16502691105492894481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-16502691105492894481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH5) = N3.frac (-16502691105492894481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-16502691105492894481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207635601026314953352295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH5)) = N3.frac (207635601026314953352295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207635601026314953352295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207635601026314953352295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH5)) = q11EdgeS002G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 4 1 q11EdgeS002G036082F04AtanH5 q11EdgeS002G036082F04AtanH4 q11EdgeS002G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9c2651f9bb7cbce : q11EdgeS002G036082F04AtanH3 = N3.frac (35300394571168822582538634963446226969893691679) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanH3_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 3 3 = q11EdgeS002G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH3 = N3.frac (35300394571168822582538634963446226969893691679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d9c2651f9bb7cbce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH4 = N3.frac (207635601026314953352295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_278c56e1499815c0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16502691105492894481 : Int) * (207635601026314953352295 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3426546186240639093420397204111093654183895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH4) = N3.frac (-3426546186240639093420397204111093654183895) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3426546186240639093420397204111093654183895 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35300394571168822582538634963446226969893691679 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH4)) = N3.frac (35300394571168822582538634963446226969893691679) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35300394571168822582538634963446226969893691679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35300394571168822582538634963446226969893691679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH4)) = q11EdgeS002G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 3 2 q11EdgeS002G036082F04AtanH4 q11EdgeS002G036082F04AtanH3 q11EdgeS002G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e35e62f3ef61a27 : q11EdgeS002G036082F04AtanH2 = N3.frac (4667898002546298257488323189156649476657112111152752283505799002058677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanH2_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 2 4 = q11EdgeS002G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH2 = N3.frac (4667898002546298257488323189156649476657112111152752283505799002058677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e35e62f3ef61a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH3 = N3.frac (35300394571168822582538634963446226969893691679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d9c2651f9bb7cbce
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16502691105492894481 : Int) * (35300394571168822582538634963446226969893691679 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-582551507510017387547434933900307510104632010480379769080294723599 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH3) = N3.frac (-582551507510017387547434933900307510104632010480379769080294723599) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-582551507510017387547434933900307510104632010480379769080294723599 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667898002546298257488323189156649476657112111152752283505799002058677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH3)) = N3.frac (4667898002546298257488323189156649476657112111152752283505799002058677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667898002546298257488323189156649476657112111152752283505799002058677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667898002546298257488323189156649476657112111152752283505799002058677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH3)) = q11EdgeS002G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 2 3 q11EdgeS002G036082F04AtanH3 q11EdgeS002G036082F04AtanH2 q11EdgeS002G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73bd9ba4992e16f6 : q11EdgeS002G036082F04AtanH1 = N3.frac (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanH1_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 1 5 = q11EdgeS002G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH1 = N3.frac (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_73bd9ba4992e16f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH2 = N3.frac (4667898002546298257488323189156649476657112111152752283505799002058677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e35e62f3ef61a27
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16502691105492894481 : Int) * (4667898002546298257488323189156649476657112111152752283505799002058677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-77032878847968844767855545093156583191911860743204125294265037555691761275578114531461637 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH2) = N3.frac (-77032878847968844767855545093156583191911860743204125294265037555691761275578114531461637) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-77032878847968844767855545093156583191911860743204125294265037555691761275578114531461637 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH2)) = N3.frac (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH2)) = q11EdgeS002G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 1 4 q11EdgeS002G036082F04AtanH2 q11EdgeS002G036082F04AtanH1 q11EdgeS002G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3063b38859f9758a : q11EdgeS002G036082F04AtanH0 = N3.frac (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanH0_exact : hsum (-q11EdgeS002G036082F04AtanDown ^ 2) 0 6 = q11EdgeS002G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge8 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (-16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F04AtanH0 = N3.frac (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3063b38859f9758a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F04AtanH1 = N3.frac (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_73bd9ba4992e16f6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16502691105492894481 : Int) * (146971501662797745507735567586958829417710962807016568967502123650213708315390290363082536443 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2425425293251586506238436791689437192303885529970548341508391064950629560668425790677409076019685307875236071083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH1) = N3.frac (-2425425293251586506238436791689437192303885529970548341508391064950629560668425790677409076019685307875236071083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2425425293251586506238436791689437192303885529970548341508391064950629560668425790677409076019685307875236071083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH1)) = N3.frac (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F04AtanDown ^ 2)) * q11EdgeS002G036082F04AtanH1)) = q11EdgeS002G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F04AtanDown ^ 2) 0 5 q11EdgeS002G036082F04AtanH1 q11EdgeS002G036082F04AtanH0 q11EdgeS002G036082F04AtanH1_exact hBridge33
theorem q11EdgeS002G036082F04AtanP0_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b2f58e8ea55e9df : q11EdgeS002G036082F04AtanP1 = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP1_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP1 = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7b2f58e8ea55e9df
  have hBridge2 : q11EdgeS002G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP0 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16502691105492894481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (16502691105492894481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP0 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 0 q11EdgeS002G036082F04AtanP0 q11EdgeS002G036082F04AtanP1 q11EdgeS002G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7347c82579de97da : q11EdgeS002G036082F04AtanP2 = N3.frac (272338813723314291759847527979400259361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP2_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP2 = N3.frac (272338813723314291759847527979400259361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7347c82579de97da
  have hBridge2 : q11EdgeS002G036082F04AtanP1 = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7b2f58e8ea55e9df
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16502691105492894481 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (272338813723314291759847527979400259361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP1 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (272338813723314291759847527979400259361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272338813723314291759847527979400259361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (272338813723314291759847527979400259361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP1 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 1 q11EdgeS002G036082F04AtanP1 q11EdgeS002G036082F04AtanP2 q11EdgeS002G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c9a5d345df2737b : q11EdgeS002G036082F04AtanP3 = N3.frac (4494323318912224991990919271578739907334007153434005486641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP3_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP3 = N3.frac (4494323318912224991990919271578739907334007153434005486641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7c9a5d345df2737b
  have hBridge2 : q11EdgeS002G036082F04AtanP2 = N3.frac (272338813723314291759847527979400259361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7347c82579de97da
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272338813723314291759847527979400259361 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4494323318912224991990919271578739907334007153434005486641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP2 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (4494323318912224991990919271578739907334007153434005486641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4494323318912224991990919271578739907334007153434005486641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4494323318912224991990919271578739907334007153434005486641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP2 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 2 q11EdgeS002G036082F04AtanP2 q11EdgeS002G036082F04AtanP3 q11EdgeS002G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98750df66ff12271 : q11EdgeS002G036082F04AtanP4 = N3.frac (74168429460222080810808678325838143686947145172241116098453768530394068128321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP4_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP4 = N3.frac (74168429460222080810808678325838143686947145172241116098453768530394068128321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98750df66ff12271
  have hBridge2 : q11EdgeS002G036082F04AtanP3 = N3.frac (4494323318912224991990919271578739907334007153434005486641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7c9a5d345df2737b
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4494323318912224991990919271578739907334007153434005486641 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (74168429460222080810808678325838143686947145172241116098453768530394068128321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP3 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (74168429460222080810808678325838143686947145172241116098453768530394068128321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74168429460222080810808678325838143686947145172241116098453768530394068128321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (74168429460222080810808678325838143686947145172241116098453768530394068128321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP3 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 3 q11EdgeS002G036082F04AtanP3 q11EdgeS002G036082F04AtanP4 q11EdgeS002G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec692a784313b101 : q11EdgeS002G036082F04AtanP5 = N3.frac (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP5_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP5 = N3.frac (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec692a784313b101
  have hBridge2 : q11EdgeS002G036082F04AtanP4 = N3.frac (74168429460222080810808678325838143686947145172241116098453768530394068128321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98750df66ff12271
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74168429460222080810808678325838143686947145172241116098453768530394068128321 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP4 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP4 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 4 q11EdgeS002G036082F04AtanP4 q11EdgeS002G036082F04AtanP5 q11EdgeS002G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b00fdca5b401a7c4 : q11EdgeS002G036082F04AtanP6 = N3.frac (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanP6_exact : (q11EdgeS002G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G036082F04AtanP6 = N3.frac (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b00fdca5b401a7c4
  have hBridge2 : q11EdgeS002G036082F04AtanP5 = N3.frac (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec692a784313b101
  have hBridge3 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4062350441 : Int) * (4062350441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16502691105492894481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F04AtanDown ^ 2) = (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanDown) := pow_two q11EdgeS002G036082F04AtanDown
  have hBridge10 : (q11EdgeS002G036082F04AtanDown ^ 2) = N3.frac (16502691105492894481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1223978681161584093866504836330599028186004497961668399147328750706471225388289682220292420696401 : Int) * (16502691105492894481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F04AtanP5 * (q11EdgeS002G036082F04AtanDown ^ 2)) = N3.frac (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F04AtanP5 * (q11EdgeS002G036082F04AtanDown ^ 2)) = q11EdgeS002G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F04AtanDown ^ 2) 5 q11EdgeS002G036082F04AtanP5 q11EdgeS002G036082F04AtanP6 q11EdgeS002G036082F04AtanP5_exact hBridge19
def q11EdgeS002G036082F04AtanSeries : QI := ⟨((8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Rat) / (45045 * 2 ^ 481)), ((8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G036082F04AtanShifted : QI := ⟨((8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Rat) / (45045 * 2 ^ 481)), ((8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G036082F04AtanPositive : QI := ⟨((8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G036082F04AtanValue : QI := ⟨((1694619481833 : Rat) / 1099511627776), ((1694619481835 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00250beb03d50144 : q11EdgeS002G036082F04AtanSeries.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5e08c71bc82b867 : q11EdgeS002G036082F04AtanSeries.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanSeries_exact : atser q11EdgeS002G036082F04AtanRatio = q11EdgeS002G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082F04AtanRatio q11EdgeS002G036082F04AtanDown q11EdgeS002G036082F04AtanUp q11EdgeS002G036082F04AtanH0 q11EdgeS002G036082F04AtanP6 q11EdgeS002G036082F04AtanSeries
    q11EdgeS002G036082F04AtanDown_exact q11EdgeS002G036082F04AtanUp_exact q11EdgeS002G036082F04AtanH0_exact q11EdgeS002G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04AtanDown = N3.frac (4062350441) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G036082F04AtanUp = N3.frac (32498803529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082F04AtanH0 = N3.frac (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3063b38859f9758a
  have hBridge7 : q11EdgeS002G036082F04AtanP6 = N3.frac (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b00fdca5b401a7c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4062350441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4062350441 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4062350441 : Int) * (8330579425201552519362101037512364629860997907204573684107273142486772144989980668969480829032881236041915168373077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (33841733001753053390915292188424911997068626617032576982850175741688594659866563911169645461362770692735499178724958603476957 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) = N3.frac (33841733001753053390915292188424911997068626617032576982850175741688594659866563911169645461362770692735499178724958603476957) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4062350441 : Int) * (20198942094918197230366457889036643606353981266418860780054693862286268604269622827919291447921040648580491229462881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) = N3.frac (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat)) = N3.frac (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33841733001753053390915292188424911997068626617032576982850175741688594659866563911169645461362770692735499178724958603476957 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) - ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat))) = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33841733001753053390915292188424911997068626617032576982850175741688594659866563911169645461362770692735499178724958603476957 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (82055181327024402377704158797135938219431926199742397580572789615578616532799156777901600725869568011939884570005166823480521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8310279413784512720817822300410237047666413497664274477754161785410316526317123946703144866882890875265663169582955872648571394954674694984953765009 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) + ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat))) = N3.frac (8310279413784512720817822300410237047666413497664274477754161785410316526317123946703144866882890875265663169582955872648571394954674694984953765009) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32498803529 : Int) * 137438953472 - (4062350441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G036082F04AtanUp - q11EdgeS002G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8310279413784512720817822300410237047666413497664274477754161785410316526317123946703144866882890875265663169582955872648571394954674694984953765009 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) + ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F04AtanUp - q11EdgeS002G036082F04AtanDown)) = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082F04AtanSeries.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00250beb03d50144
  have hBridge52 : q11EdgeS002G036082F04AtanSeries.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5e08c71bc82b867
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) - ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat))) = q11EdgeS002G036082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanH0) + ((q11EdgeS002G036082F04AtanDown * q11EdgeS002G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F04AtanUp - q11EdgeS002G036082F04AtanDown)) = q11EdgeS002G036082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4ad1b31ac5c7ef2d : q11EdgeS002G036082F04AtanShifted.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fee7b2eececb02a6 : q11EdgeS002G036082F04AtanShifted.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanShifted_exact : atanS q11EdgeS002G036082F04AtanReduced = q11EdgeS002G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082F04AtanReduced q11EdgeS002G036082F04AtanRatio q11EdgeS002G036082F04AtanIndex q11EdgeS002G036082F04AtanSeries q11EdgeS002G036082F04AtanShifted
    q11EdgeS002G036082F04AtanIndex_exact q11EdgeS002G036082F04AtanRatio_exact q11EdgeS002G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04AtanSeries.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00250beb03d50144
  have hBridge5 : q11EdgeS002G036082F04AtanSeries.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5e08c71bc82b867
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082F04AtanSeries.lo) = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082F04AtanSeries.hi) = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082F04AtanShifted.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ad1b31ac5c7ef2d
  have hBridge17 : q11EdgeS002G036082F04AtanShifted.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fee7b2eececb02a6
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082F04AtanSeries.lo) = q11EdgeS002G036082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082F04AtanSeries.hi) = q11EdgeS002G036082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b38ce6e1d3b41041 : q11EdgeS002G036082F04AtanPositive.lo = N3.frac (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36d3de4043c6f426 : q11EdgeS002G036082F04AtanPositive.hi = N3.frac (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F04AtanPositive_exact : atanP q11EdgeS002G036082F04AtanMagnitude = q11EdgeS002G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082F04AtanMagnitude q11EdgeS002G036082F04AtanReduced q11EdgeS002G036082F04AtanShifted q11EdgeS002G036082F04AtanPositive
    q11EdgeS002G036082F04AtanReduced_exact q11EdgeS002G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04AtanMagnitude = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (34706576980001453833349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33680737691051453833348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082F04AtanShifted.lo = N3.frac (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ad1b31ac5c7ef2d
  have hBridge24 : q11EdgeS002G036082F04AtanShifted.hi = N3.frac (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fee7b2eececb02a6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8310279414040297489067006772166442445528250718367085220661663676233595635864716889930238690759674280573487230603928902224776551087612711628398664849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F04AtanShifted.hi) = N3.frac (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8310279413784512720249179893813957939188923677200122425893498536846101711083754514667185054310592718794805076552679766325827994884538888898233754479 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F04AtanShifted.lo) = N3.frac (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082F04AtanPositive.lo = N3.frac (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b38ce6e1d3b41041
  have hBridge46 : q11EdgeS002G036082F04AtanPositive.hi = N3.frac (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_36d3de4043c6f426
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F04AtanShifted.hi) = q11EdgeS002G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F04AtanShifted.lo) = q11EdgeS002G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082F04AtanValue_exact : atanI q11EdgeS002G036082F04AtanArgument = q11EdgeS002G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082F04AtanArgument q11EdgeS002G036082F04AtanMagnitude q11EdgeS002G036082F04AtanPositive q11EdgeS002G036082F04AtanValue
    q11EdgeS002G036082F04AtanMagnitude_exact q11EdgeS002G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04AtanArgument = N3.frac (34706576980001453833349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (34706576980001453833349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34706576980001453833349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F04AtanPositive.lo = N3.frac (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b38ce6e1d3b41041
  have hBridge10 : q11EdgeS002G036082F04AtanPositive.hi = N3.frac (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_36d3de4043c6f426
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694619481833 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 478583987064401827978623900571538418515395063097569083276104530854675429884534254818374671803010824471605560919644898007842053619578396071262777393967892858404864 rfl
  have hInt13 : (8267552403091999069503134648842692869672217516442761669266749265852595714135924057238237382782167165920453254759910424320429902079220434123883309097065536823169139 : Int) * 1099511627776 < ((1694619481833 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4885611395968735305146072724795938092198014488001964970162109780604860930861328414490066048278127627710950748298333057937190221178759189821294022606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G036082F04AtanPositive.lo) = N3.frac (1694619481833) 1099511627776 := root129_rdn_cert (1694619481833 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694619481835 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 478584028479673417296965256538211716895609864054233806607477501272559076393375555184289971138121001381972081961522704751885193405387095523249883411404597911093247 rfl
  have hInt17 : (8267552403096877776820945060540887816094130043781310225731757451673192984714031311795394943821146600608294174982692542055489499043612360622552350750026035787788173 : Int) * 1099511627776 ≤ (1694619481835 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4885611354553463715827731368829264793817799687045300246830736810186977284352487114124150748943017450800584227256455251193147081392950490369306916588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G036082F04AtanPositive.hi) = N3.frac (1694619481835) 1099511627776 := root129_rup_cert (1694619481835 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082F04AtanValue.lo = N3.frac (1694619481833) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082F04AtanValue.hi = N3.frac (1694619481835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694619481833 : Int) * 1099511627776 = (1694619481833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082F04AtanPositive.lo) = q11EdgeS002G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694619481835 : Int) * 1099511627776 = (1694619481835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082F04AtanPositive.hi) = q11EdgeS002G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082F04 : EV := ⟨⟨((7385699419459 : Rat) / 1099511627776), ((7385699419729 : Rat) / 1099511627776)⟩, ⟨((4243967711537 : Rat) / 2199023255552), ((4243967711615 : Rat) / 2199023255552)⟩, ⟨((1694619481833 : Rat) / 1099511627776), ((1694619481835 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G036082F04AtU_exact : edge q11EdgeS002G036082F04U q11EdgeS002G036082Y = q11EdgeS002G036082F04 := by
  refine q11Edge082_exact q11EdgeS002G036082F04U q11EdgeS002G036082Y q11EdgeS002G036082F04LogArgument q11EdgeS002G036082F04AtanArgument q11EdgeS002G036082F04LogValue q11EdgeS002G036082F04AtanValue q11EdgeS002G036082F04
    q11EdgeS002G036082F04LogArgument_exact q11EdgeS002G036082F04AtanArgument_exact q11EdgeS002G036082F04LogValue_exact q11EdgeS002G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F04U = N3.frac (34706576980001453833349) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (34706576980001453833349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34706576980001453833349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082F04LogValue.lo = N3.frac (4243967711537) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082F04LogValue.hi = N3.frac (4243967711615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4243967711537 : Int) * (2199023255552 : Int) = (4243967711537 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) = N3.frac (4243967711537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4243967711615 : Int) * (2199023255552 : Int) = (4243967711615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) = N3.frac (4243967711615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082F04AtanValue.lo = N3.frac (1694619481833) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082F04AtanValue.hi = N3.frac (1694619481835) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4243967711537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044944455985 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (2044944455985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216674588436603126870391652352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34706576980001453833349 : Int) * (2044944455985 : Int) * (2216674588436603126870391652352000 : Int) = (14194604436294119446749392731128753 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (14194604436294119446749392731128753) (2216674588436603126870391652352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1694619481833 : Int) * (8658885111080480964337467392 : Int) = (2716261319194347129133359375 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.lo) = N3.frac (2716261319194347129133359375) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216674588436603126870391652352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216674588436603126870391652352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14194604436294119446749392731128753 : Int) * 8658885111080480964337467392 + (2716261319194347129133359375 : Int) * 2216674588436603126870391652352000) * (2216674588436603126870391652352000 : Int) = (14889967334007872311807532731128753 : Int) * 2216674588436603126870391652352000 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.lo)) = N3.frac (14889967334007872311807532731128753) (2216674588436603126870391652352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4243967711615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044944456063 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (2044944456063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34706576980001453833349 : Int) * (2044944456063 : Int) * (11083372942183015634351958261760000 : Int) = (70973022184177710238187077054644987 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (70973022184177710238187077054644987) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (1694619481835 : Int) * (8658885111080480964337467392 : Int) = (2716261319197552876911328125 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.hi) = N3.frac (2716261319197552876911328125) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70973022184177710238187077054644987 : Int) * 8658885111080480964337467392 + (2716261319197552876911328125 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (74449836672750577920633577054644987 : Int) * 11083372942183015634351958261760000 * 8658885111080480964337467392 := rfl
  have hBridge77 : ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.hi)) = N3.frac (74449836672750577920633577054644987) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216674588436603126870391652352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7385699419459 : Int) * 2216674588436603126870391652352000 ≤ (14889967334007872311807532731128753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725299001224787709648004949475328 rfl
  have hInt80 : (14889967334007872311807532731128753 : Int) * 1099511627776 < ((7385699419459 : Int)+1) * 2216674588436603126870391652352000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491375587211815417222386702876671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.lo))) = N3.frac (7385699419459) 1099511627776 := root129_rdn_cert (7385699419459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7385699419729 : Int)-1) * 11083372942183015634351958261760000 < (74449836672750577920633577054644987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213088550139687392925826167078911 rfl
  have hInt84 : (74449836672750577920633577054644987 : Int) * 1099511627776 ≤ (7385699419729 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7870284392043328241426132094681088 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.hi))) = N3.frac (7385699419729) 1099511627776 := root129_rup_cert (7385699419729 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082F04.g.lo = N3.frac (7385699419459) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7385699419459 : Int) * 1099511627776 = (7385699419459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.lo))) = q11EdgeS002G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082F04.g.hi = N3.frac (7385699419729) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7385699419729 : Int) * 1099511627776 = (7385699419729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F04AtanValue.hi))) = q11EdgeS002G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082F04.l.lo = N3.frac (4243967711537) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4243967711537 : Int) * 2199023255552 = (4243967711537 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.lo) = q11EdgeS002G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082F04.l.hi = N3.frac (4243967711615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4243967711615 : Int) * 2199023255552 = (4243967711615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F04LogValue.hi) = q11EdgeS002G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082F04.a.lo = N3.frac (1694619481833) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694619481833 : Int) * 1099511627776 = (1694619481833 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082F04AtanValue.lo = q11EdgeS002G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082F04.a.hi = N3.frac (1694619481835) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694619481835 : Int) * 1099511627776 = (1694619481835 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G036082F04AtanValue.hi = q11EdgeS002G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082F04_exact : edge (q11EdgeS002G036082X + frequencyEdge 4) q11EdgeS002G036082Y = q11EdgeS002G036082F04 := by
  rw [q11EdgeS002G036082F04U_exact]
  exact q11EdgeS002G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
