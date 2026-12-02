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
def q11EdgeS002G036082F02U : Rat := ((24626308011312569823349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082F02LogArgument : Rat := ((607507392514791099202672866992146425065575801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082F02AtanArgument : Rat := ((24626308011312569823349 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082F02U_exact : q11EdgeS002G036082X + frequencyEdge 2 = q11EdgeS002G036082F02U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 2 + (5 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (24626308011312569823349 : Int) * 5040134484344442005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G036082X + frequencyEdge 2) = N3.frac (24626308011312569823349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082F02U = N3.frac (24626308011312569823349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24626308011312569823349 : Int) * 5040134484344442005000 = (24626308011312569823349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X + frequencyEdge 2) = q11EdgeS002G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082F02LogArgument_exact : q11EdgeS002G036082F02U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082F02LogArgument := by
  have hBridge1 : q11EdgeS002G036082F02U = N3.frac (24626308011312569823349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24626308011312569823349 : Int) * (24626308011312569823349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (606455046268037657610570366992146425065575801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082F02U * q11EdgeS002G036082F02U) = N3.frac (606455046268037657610570366992146425065575801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02U ^ 2) = (q11EdgeS002G036082F02U * q11EdgeS002G036082F02U) := pow_two q11EdgeS002G036082F02U
  have hBridge8 : (q11EdgeS002G036082F02U ^ 2) = N3.frac (606455046268037657610570366992146425065575801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((606455046268037657610570366992146425065575801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082F02U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082F02LogArgument = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 = (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082F02U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082F02AtanArgument_exact : q11EdgeS002G036082F02U / q11EdgeS002G036082Y = q11EdgeS002G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G036082F02U = N3.frac (24626308011312569823349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24626308011312569823349 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (24626308011312569823349 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082F02U / q11EdgeS002G036082Y) = N3.frac (24626308011312569823349) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082F02AtanArgument = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24626308011312569823349 : Int) * 1025839288950000000000 = (24626308011312569823349 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082F02U / q11EdgeS002G036082Y) = q11EdgeS002G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082F02LogK : Int := 5
def q11EdgeS002G036082F02LogDown : Rat := ((821707338919 : Rat) / 1099511627776)
def q11EdgeS002G036082F02LogUp : Rat := ((102713417365 : Rat) / 137438953472)
def q11EdgeS002G036082F02LogY : Rat := ((-277804288857 : Rat) / 1921218966695)
theorem q11EdgeS002G036082F02LogK_exact : logRed q11EdgeS002G036082F02LogArgument = q11EdgeS002G036082F02LogK := by
  have hBridge1 : q11EdgeS002G036082F02LogArgument = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3498941759245860663198946713601381581935799 : Int) * 607507392514791099202672866992146425065575801 + (83676601120531559627505290496325976748581686 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082F02LogArgument.num = (607507392514791099202672866992146425065575801 : Int) ∧ q11EdgeS002G036082F02LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-3498941759245860663198946713601381581935799) (83676601120531559627505290496325976748581686) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 607507392514791099202672866992146425065575801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (607507392514791099202672866992146425065575801 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 607507392514791099202672866992146425065575801 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406447289924448228966333458156934720400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607507392514791099202672866992146425065575801 : Int) * 1 * (406447289924448228966333458156934720400000000 : Int) = (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082F02LogArgument / pow2z (4 : Int)) = N3.frac (607507392514791099202672866992146425065575801) (406447289924448228966333458156934720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406447289924448228966333458156934720400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406447289924448228966333458156934720399999999 rfl
  have hInt41 : (4 : Int) * 406447289924448228966333458156934720400000000 < (607507392514791099202672866992146425065575801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196733017846580381742684768348700393596727402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 607507392514791099202672866992146425065575801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G036082F02LogDown_exact : rdn (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK) = q11EdgeS002G036082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogArgument = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607507392514791099202672866992146425065575801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK) = N3.frac (607507392514791099202672866992146425065575801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812894579848896457932666916313869440800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821707338919 : Int) * 812894579848896457932666916313869440800000000 ≤ (607507392514791099202672866992146425065575801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576050074310579831504330060227850005025048576 rfl
  have hInt18 : (607507392514791099202672866992146425065575801 : Int) * 1099511627776 < ((821707338919 : Int)+1) * 812894579848896457932666916313869440800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236844505538316626428336856086019435774951423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK)) = N3.frac (821707338919) 1099511627776 := root129_rdn_cert (821707338919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F02LogDown = N3.frac (821707338919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821707338919 : Int) * 1099511627776 = (821707338919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK)) = q11EdgeS002G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F02LogUp_exact : rup (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK) = q11EdgeS002G036082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogArgument = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607507392514791099202672866992146425065575801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (607507392514791099202672866992146425065575801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK) = N3.frac (607507392514791099202672866992146425065575801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812894579848896457932666916313869440800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821707338920 : Int)-1) * 812894579848896457932666916313869440800000000 < (607507392514791099202672866992146425065575801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576050074310579831504330060227850005025048575 rfl
  have hInt18 : (607507392514791099202672866992146425065575801 : Int) * 1099511627776 ≤ (821707338920 : Int) * 812894579848896457932666916313869440800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236844505538316626428336856086019435774951424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK)) = N3.frac (821707338920) 1099511627776 := root129_rup_cert (821707338920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F02LogUp = N3.frac (102713417365) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821707338920 : Int) * 137438953472 = (102713417365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082F02LogArgument / pow2z q11EdgeS002G036082F02LogK)) = q11EdgeS002G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F02LogY_exact : logCoordinate q11EdgeS002G036082F02LogDown = q11EdgeS002G036082F02LogY := by
  have hBridge1 : q11EdgeS002G036082F02LogDown = N3.frac (821707338919) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821707338919 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277804288857 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082F02LogDown - (1 : Rat)) = N3.frac (-277804288857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821707338919 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921218966695 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082F02LogDown + (1 : Rat)) = N3.frac (1921218966695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277804288857 : Int) * 1099511627776 * (1921218966695 : Int) = (-277804288857 : Int) * 1099511627776 * (1921218966695 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082F02LogDown - (1 : Rat)) / (q11EdgeS002G036082F02LogDown + (1 : Rat))) = N3.frac (-277804288857) (1921218966695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082F02LogDown = ((q11EdgeS002G036082F02LogDown - (1 : Rat)) / (q11EdgeS002G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082F02LogDown = N3.frac (-277804288857) (1921218966695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt23 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277804288857 : Int) * 1921218966695 = (-277804288857 : Int) * 1921218966695 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082F02LogDown = q11EdgeS002G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082F02LogH0 : Rat := ((7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724 : Rat) / 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875)
def q11EdgeS002G036082F02LogH1 : Rat := ((2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803 : Rat) / 6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625)
def q11EdgeS002G036082F02LogH2 : Rat := ((112312387491250595191909620151968146163851796883520677546450164825739745824 : Rat) / 553163961005645909210297446081509927891450463032039349569253197897399546875)
def q11EdgeS002G036082F02LogH3 : Rat := ((21763400568831968224585981920796199616948828030001 : Rat) / 149864975459849346692968403548897999567696591656875)
def q11EdgeS002G036082F02LogH4 : Rat := ((41296482504040730160751316 : Rat) / 365417149480871748403079475)
def q11EdgeS002G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F02LogP1 : Rat := ((77175222907343494366449 : Rat) / 3691082317988603519223025)
def q11EdgeS002G036082F02LogP2 : Rat := ((5956015030798156039245118622474268199896869601 : Rat) / 13624088678168122426633491231717999960699690150625)
def q11EdgeS002G036082F02LogP3 : Rat := ((459656787641336020062875003532606373400185196236815633017733862416849 : Rat) / 50287632818695082655481586007409993444677314821094486324477563445218140625)
def q11EdgeS002G036082F02LogP4 : Rat := ((35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201 : Rat) / 185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625)
def q11EdgeS002G036082F02LogP5 : Rat := ((2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249 : Rat) / 685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625)
def q11EdgeS002G036082F02LogP6 : Rat := ((211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801 : Rat) / 2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625)
theorem q11EdgeS002G036082F02LogH6_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 6 0 = q11EdgeS002G036082F02LogH6 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082F02LogH5_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 5 1 = q11EdgeS002G036082F02LogH5 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3691082317988603519223025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH6)) = q11EdgeS002G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 5 0 q11EdgeS002G036082F02LogH6 q11EdgeS002G036082F02LogH5 q11EdgeS002G036082F02LogH6_exact hBridge32
theorem q11EdgeS002G036082F02LogH4_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 4 2 = q11EdgeS002G036082F02LogH4 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH4 = N3.frac (41296482504040730160751316) (365417149480871748403079475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40601905497874638711453275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (1 : Int) * (40601905497874638711453275 : Int) = (77175222907343494366449 : Int) * 3691082317988603519223025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH5) = N3.frac (77175222907343494366449) (40601905497874638711453275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40601905497874638711453275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365417149480871748403079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40601905497874638711453275 + (77175222907343494366449 : Int) * 9) * (365417149480871748403079475 : Int) = (41296482504040730160751316 : Int) * 9 * 40601905497874638711453275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH5)) = N3.frac (41296482504040730160751316) (365417149480871748403079475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365417149480871748403079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365417149480871748403079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41296482504040730160751316 : Int) * 365417149480871748403079475 = (41296482504040730160751316 : Int) * 365417149480871748403079475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH5)) = q11EdgeS002G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 4 1 q11EdgeS002G036082F02LogH5 q11EdgeS002G036082F02LogH4 q11EdgeS002G036082F02LogH5_exact hBridge32
theorem q11EdgeS002G036082F02LogH3_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 3 3 = q11EdgeS002G036082F02LogH3 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH3 = N3.frac (21763400568831968224585981920796199616948828030001) (149864975459849346692968403548897999567696591656875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH4 = N3.frac (41296482504040730160751316) (365417149480871748403079475) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365417149480871748403079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (41296482504040730160751316 : Int) * (149864975459849346692968403548897999567696591656875 : Int) = (354118360282061554161924270953628250135029221876 : Int) * 3691082317988603519223025 * 365417149480871748403079475 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH4) = N3.frac (354118360282061554161924270953628250135029221876) (149864975459849346692968403548897999567696591656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149864975459849346692968403548897999567696591656875 + (354118360282061554161924270953628250135029221876 : Int) * 7) * (149864975459849346692968403548897999567696591656875 : Int) = (21763400568831968224585981920796199616948828030001 : Int) * 7 * 149864975459849346692968403548897999567696591656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH4)) = N3.frac (21763400568831968224585981920796199616948828030001) (149864975459849346692968403548897999567696591656875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21763400568831968224585981920796199616948828030001 : Int) * 149864975459849346692968403548897999567696591656875 = (21763400568831968224585981920796199616948828030001 : Int) * 149864975459849346692968403548897999567696591656875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH4)) = q11EdgeS002G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 3 2 q11EdgeS002G036082F02LogH4 q11EdgeS002G036082F02LogH3 q11EdgeS002G036082F02LogH4_exact hBridge32
theorem q11EdgeS002G036082F02LogH2_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 2 4 = q11EdgeS002G036082F02LogH2 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH2 = N3.frac (112312387491250595191909620151968146163851796883520677546450164825739745824) (553163961005645909210297446081509927891450463032039349569253197897399546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH3 = N3.frac (21763400568831968224585981920796199616948828030001) (149864975459849346692968403548897999567696591656875) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149864975459849346692968403548897999567696591656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (21763400568831968224585981920796199616948828030001 : Int) * (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) = (1679595290121413349850130935666160585561704277112807632599525246259836449 : Int) * 3691082317988603519223025 * 149864975459849346692968403548897999567696591656875 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH3) = N3.frac (1679595290121413349850130935666160585561704277112807632599525246259836449) (553163961005645909210297446081509927891450463032039349569253197897399546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 553163961005645909210297446081509927891450463032039349569253197897399546875 + (1679595290121413349850130935666160585561704277112807632599525246259836449 : Int) * 5) * (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) = (112312387491250595191909620151968146163851796883520677546450164825739745824 : Int) * 5 * 553163961005645909210297446081509927891450463032039349569253197897399546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH3)) = N3.frac (112312387491250595191909620151968146163851796883520677546450164825739745824) (553163961005645909210297446081509927891450463032039349569253197897399546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112312387491250595191909620151968146163851796883520677546450164825739745824 : Int) * 553163961005645909210297446081509927891450463032039349569253197897399546875 = (112312387491250595191909620151968146163851796883520677546450164825739745824 : Int) * 553163961005645909210297446081509927891450463032039349569253197897399546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH3)) = q11EdgeS002G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 2 3 q11EdgeS002G036082F02LogH3 q11EdgeS002G036082F02LogH2 q11EdgeS002G036082F02LogH3_exact hBridge32
theorem q11EdgeS002G036082F02LogH1_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 1 5 = q11EdgeS002G036082F02LogH1 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH1 = N3.frac (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803) (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH2 = N3.frac (112312387491250595191909620151968146163851796883520677546450164825739745824) (553163961005645909210297446081509927891450463032039349569253197897399546875) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553163961005645909210297446081509927891450463032039349569253197897399546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (112312387491250595191909620151968146163851796883520677546450164825739745824 : Int) * (2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875 : Int) = (8667733539893201868517729093951980055503387911665177507306996484775764814272491488847573173458976 : Int) * 3691082317988603519223025 * 553163961005645909210297446081509927891450463032039349569253197897399546875 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH2) = N3.frac (8667733539893201868517729093951980055503387911665177507306996484775764814272491488847573173458976) (2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875 + (8667733539893201868517729093951980055503387911665177507306996484775764814272491488847573173458976 : Int) * 3) * (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 : Int) = (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803 : Int) * 3 * 2041773715416476991207046054658260980634597963038275577078896295903148469335180396825697987066796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH2)) = N3.frac (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803) (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803 : Int) * 6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 = (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803 : Int) * 6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH2)) = q11EdgeS002G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 1 4 q11EdgeS002G036082F02LogH2 q11EdgeS002G036082F02LogH1 q11EdgeS002G036082F02LogH2_exact hBridge32
theorem q11EdgeS002G036082F02LogH0_exact : hsum (q11EdgeS002G036082F02LogY ^ 2) 0 6 = q11EdgeS002G036082F02LogH0 := by
  have hBridge1 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt2 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge6 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge8 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F02LogH0 = N3.frac (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724) (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F02LogH1 = N3.frac (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803) (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625) := rfl
  have hInt19 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77175222907343494366449 : Int) * (2067776916036156596812599241940116920801108126773271109600817285357475763777997871292240706587173803 : Int) * (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) = (53193714805916559317434192960462280739286380942547991292843143907100489074381178787038322810616506780038224895816978311849 : Int) * 3691082317988603519223025 * 6125321146249430973621138163974782941903793889114826731236688887709445408005541190477093961200390625 := rfl
  have hBridge23 : ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH1) = N3.frac (53193714805916559317434192960462280739286380942547991292843143907100489074381178787038322810616506780038224895816978311849) (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 + (53193714805916559317434192960462280739286380942547991292843143907100489074381178787038322810616506780038224895816978311849 : Int) * 1) * (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) = (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724 : Int) * 1 * 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH1)) = N3.frac (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724) (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724 : Int) * 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 = (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724 : Int) * 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F02LogY ^ 2) * q11EdgeS002G036082F02LogH1)) = q11EdgeS002G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 0 5 q11EdgeS002G036082F02LogH1 q11EdgeS002G036082F02LogH0 q11EdgeS002G036082F02LogH1_exact hBridge32
theorem q11EdgeS002G036082F02LogP0_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F02LogP0 := by
  have hBridge1 : q11EdgeS002G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082F02LogP1_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F02LogP1 := by
  have hBridge1 : q11EdgeS002G036082F02LogP1 = N3.frac (77175222907343494366449) (3691082317988603519223025) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77175222907343494366449 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP0 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77175222907343494366449 : Int) * 3691082317988603519223025 = (77175222907343494366449 : Int) * 3691082317988603519223025 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP0 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 0 q11EdgeS002G036082F02LogP0 q11EdgeS002G036082F02LogP1 q11EdgeS002G036082F02LogP0_exact hBridge19
theorem q11EdgeS002G036082F02LogP2_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F02LogP2 := by
  have hBridge1 : q11EdgeS002G036082F02LogP2 = N3.frac (5956015030798156039245118622474268199896869601) (13624088678168122426633491231717999960699690150625) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP1 = N3.frac (77175222907343494366449) (3691082317988603519223025) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13624088678168122426633491231717999960699690150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77175222907343494366449 : Int) * (77175222907343494366449 : Int) * (13624088678168122426633491231717999960699690150625 : Int) = (5956015030798156039245118622474268199896869601 : Int) * 3691082317988603519223025 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP1 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (5956015030798156039245118622474268199896869601) (13624088678168122426633491231717999960699690150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13624088678168122426633491231717999960699690150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13624088678168122426633491231717999960699690150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5956015030798156039245118622474268199896869601 : Int) * 13624088678168122426633491231717999960699690150625 = (5956015030798156039245118622474268199896869601 : Int) * 13624088678168122426633491231717999960699690150625 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP1 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 1 q11EdgeS002G036082F02LogP1 q11EdgeS002G036082F02LogP2 q11EdgeS002G036082F02LogP1_exact hBridge19
theorem q11EdgeS002G036082F02LogP3_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F02LogP3 := by
  have hBridge1 : q11EdgeS002G036082F02LogP3 = N3.frac (459656787641336020062875003532606373400185196236815633017733862416849) (50287632818695082655481586007409993444677314821094486324477563445218140625) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP2 = N3.frac (5956015030798156039245118622474268199896869601) (13624088678168122426633491231717999960699690150625) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (13624088678168122426633491231717999960699690150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50287632818695082655481586007409993444677314821094486324477563445218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5956015030798156039245118622474268199896869601 : Int) * (77175222907343494366449 : Int) * (50287632818695082655481586007409993444677314821094486324477563445218140625 : Int) = (459656787641336020062875003532606373400185196236815633017733862416849 : Int) * 13624088678168122426633491231717999960699690150625 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP2 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (459656787641336020062875003532606373400185196236815633017733862416849) (50287632818695082655481586007409993444677314821094486324477563445218140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50287632818695082655481586007409993444677314821094486324477563445218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50287632818695082655481586007409993444677314821094486324477563445218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (459656787641336020062875003532606373400185196236815633017733862416849 : Int) * 50287632818695082655481586007409993444677314821094486324477563445218140625 = (459656787641336020062875003532606373400185196236815633017733862416849 : Int) * 50287632818695082655481586007409993444677314821094486324477563445218140625 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP2 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 2 q11EdgeS002G036082F02LogP2 q11EdgeS002G036082F02LogP3 q11EdgeS002G036082F02LogP2_exact hBridge19
theorem q11EdgeS002G036082F02LogP4_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F02LogP4 := by
  have hBridge1 : q11EdgeS002G036082F02LogP4 = N3.frac (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201) (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP3 = N3.frac (459656787641336020062875003532606373400185196236815633017733862416849) (50287632818695082655481586007409993444677314821094486324477563445218140625) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (50287632818695082655481586007409993444677314821094486324477563445218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (459656787641336020062875003532606373400185196236815633017733862416849 : Int) * (77175222907343494366449 : Int) * (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 : Int) = (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201 : Int) * 50287632818695082655481586007409993444677314821094486324477563445218140625 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP3 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201) (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201 : Int) * 185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 = (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201 : Int) * 185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP3 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 3 q11EdgeS002G036082F02LogP3 q11EdgeS002G036082F02LogP4 q11EdgeS002G036082F02LogP3_exact hBridge19
theorem q11EdgeS002G036082F02LogP5_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F02LogP5 := by
  have hBridge1 : q11EdgeS002G036082F02LogP5 = N3.frac (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249) (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP4 = N3.frac (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201) (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35474115047093559632695445802162729712332079297802580177926553640855036706612612279197899201 : Int) * (77175222907343494366449 : Int) * (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 : Int) = (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249 : Int) * 185615792310588817382458732241660089148599814821661416098081481445740769939561854256881635187890625 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP4 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249) (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249 : Int) * 685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 = (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249 : Int) * 685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP4 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 4 q11EdgeS002G036082F02LogP4 q11EdgeS002G036082F02LogP5 q11EdgeS002G036082F02LogP4_exact hBridge19
theorem q11EdgeS002G036082F02LogP6_exact : (q11EdgeS002G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F02LogP6 := by
  have hBridge1 : q11EdgeS002G036082F02LogP6 = N3.frac (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801) (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625) := rfl
  have hBridge2 : q11EdgeS002G036082F02LogP5 = N3.frac (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249) (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625) := rfl
  have hBridge3 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hInt4 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge8 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge10 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge9.trans hBridge8
  have hInt11 : (685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2737722736200193425810808415090507011538801710051252096111919024383374287143815028660851728747008157594939258307249 : Int) * (77175222907343494366449 : Int) * (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 : Int) = (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801 : Int) * 685123168937059381199953860465845468344147143090064693758617000871224989921149074098763580856357155526442049749888681640625 * 3691082317988603519223025 := rfl
  have hBridge15 : (q11EdgeS002G036082F02LogP5 * (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801) (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801 : Int) * 2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 = (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801 : Int) * 2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 := rfl
  have hBridge19 : (q11EdgeS002G036082F02LogP5 * (q11EdgeS002G036082F02LogY ^ 2)) = q11EdgeS002G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02LogY ^ 2) 5 q11EdgeS002G036082F02LogP5 q11EdgeS002G036082F02LogP6 q11EdgeS002G036082F02LogP5_exact hBridge19
def q11EdgeS002G036082F02LogPositive : QI := ⟨((1745199178961 : Rat) / 549755813888), ((3490398357979 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F02LogPositive_exact : logPos q11EdgeS002G036082F02LogArgument q11EdgeS002G036082F02LogK = q11EdgeS002G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082F02LogArgument q11EdgeS002G036082F02LogK q11EdgeS002G036082F02LogDown q11EdgeS002G036082F02LogUp q11EdgeS002G036082F02LogY q11EdgeS002G036082F02LogH0 q11EdgeS002G036082F02LogP6 q11EdgeS002G036082F02LogPositive
    q11EdgeS002G036082F02LogDown_exact q11EdgeS002G036082F02LogUp_exact q11EdgeS002G036082F02LogY_exact q11EdgeS002G036082F02LogH0_exact q11EdgeS002G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02LogDown = N3.frac (821707338919) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F02LogUp = N3.frac (102713417365) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G036082F02LogY = N3.frac (-277804288857) (1921218966695) := rfl
  have hBridge7 : q11EdgeS002G036082F02LogH0 = N3.frac (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724) (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875) := rfl
  have hBridge8 : q11EdgeS002G036082F02LogP6 = N3.frac (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801) (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821707338919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821707338918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921218966695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921218966694 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277804288857 : Int) * 1 < (0 : Int) * 1921218966695 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277804288856 rfl
  have hBridge16 : q11EdgeS002G036082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082F02LogY) = N3.frac (277804288857) (1921218966695) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277804288857) (1921218966695))
  have hInt18 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277804288857 : Int) * (7589548573113569752516926658084762432524904954933259622637630153490575378207020993873437712230545217570900772144592476358724 : Int) * (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) = (-2108409144099474315394630296104463017195370667946749823363799023398229049194555282927479717508091625400666429982540707672907905647938468 : Int) * 1921218966695 * 7536354858307653193199492465124300151785618573990711631344787009583474889132639815086399389419928710790862547248775498046875 := rfl
  have hBridge22 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0) = N3.frac (-2108409144099474315394630296104463017195370667946749823363799023398229049194555282927479717508091625400666429982540707672907905647938468) (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2108409144099474315394630296104463017195370667946749823363799023398229049194555282927479717508091625400666429982540707672907905647938468 : Int) * (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) = (-4216818288198948630789260592208926034390741335893499646727598046796458098389110565854959435016183250801332859965081415345815811295876936 : Int) * 1 * 14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) = N3.frac (-4216818288198948630789260592208926034390741335893499646727598046796458098389110565854959435016183250801332859965081415345815811295876936) (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4858466926923634203553129746517172383844228593226334191528625914594556448506736192352228670558056573047201236124032164593057508841242026786708441553489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277804288857 : Int) * (211284362424752278150249214842911399715831474569800875937863031360394025716614306536929127619545358413191502242684501477053729455439088801 : Int) * (4858466926923634203553129746517172383844228593226334191528625914594556448506736192352228670558056573047201236124032164593057508841242026786708441553489990234375 : Int) = (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 1921218966695 * 2528846014507898743838519924099792088245954309351428683808539385066439936386491219222961425417293315634581540851808348065751245001786491582275390625 := rfl
  have hBridge32 : ((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) = N3.frac (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457) (4858466926923634203553129746517172383844228593226334191528625914594556448506736192352228670558056573047201236124032164593057508841242026786708441553489990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921218966695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277804288857 : Int) * (-277804288857 : Int) * (3691082317988603519223025 : Int) = (77175222907343494366449 : Int) * 1921218966695 * 1921218966695 := rfl
  have hBridge37 : (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) = N3.frac (77175222907343494366449) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082F02LogY ^ 2) = (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogY) := pow_two q11EdgeS002G036082F02LogY
  have hBridge39 : (q11EdgeS002G036082F02LogY ^ 2) = N3.frac (77175222907343494366449) (3691082317988603519223025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3691082317988603519223025 - (77175222907343494366449 : Int) * 1) * (3691082317988603519223025 : Int) = (3613907095081260024856576 : Int) * 1 * 3691082317988603519223025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2)) = N3.frac (3613907095081260024856576) (3691082317988603519223025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4858466926923634203553129746517172383844228593226334191528625914594556448506736192352228670558056573047201236124032164593057508841242026786708441553489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3691082317988603519223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4756883370727680163470363106038691694135129093962222586845217769513054911609874092229939912443641585046255798317464592006839632727312890871442885836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3613907095081260024856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 3691082317988603519223025 * (4756883370727680163470363106038691694135129093962222586845217769513054911609874092229939912443641585046255798317464592006839632727312890871442885836800000000000 : Int) = (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 4858466926923634203553129746517172383844228593226334191528625914594556448506736192352228670558056573047201236124032164593057508841242026786708441553489990234375 * (3613907095081260024856576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))) = N3.frac (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457) (4756883370727680163470363106038691694135129093962222586845217769513054911609874092229939912443641585046255798317464592006839632727312890871442885836800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4756883370727680163470363106038691694135129093962222586845217769513054911609874092229939912443641585046255798317464592006839632727312890871442885836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * (2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 : Int) = (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 1 * 4756883370727680163470363106038691694135129093962222586845217769513054911609874092229939912443641585046255798317464592006839632727312890871442885836800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2)))) = N3.frac (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457) (2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G036082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G036082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102713417365 : Int) * 1099511627776 - (821707338919 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821707338919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821707338919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821707338919 : Int) = (1 : Int) * 1099511627776 * (821707338919 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) / q11EdgeS002G036082F02LogDown) = N3.frac (1) (821707338919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4216818288198948630789260592208926034390741335893499646727598046796458098389110565854959435016183250801332859965081415345815811295876936 : Int) * 2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 - (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125) * (5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000 : Int) = (-1523918953168189943236484022226299873063567476773739679375670827855355032642056721237485798036731810571037878448928633030429803823162184594285533386790485772119 : Int) * 14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 * 2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) = N3.frac (-1523918953168189943236484022226299873063567476773739679375670827855355032642056721237485798036731810571037878448928633030429803823162184594285533386790485772119) (5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1523918953168189943236484022226299873063567476773739679375670827855355032642056721237485798036731810571037878448928633030429803823162184594285533386790485772119 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000) * (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Int) = (162214772251268586616222098861001187834305983600278696347170290985608308436341944616587044240385873467525346269195554606155663059037602428487468356882171617139629944417 : Int) * 5232571707800448179817399416642560863548642003358444845529739546464360402770861501452933903688005743550881378149211051207523596000044179958587174420480000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogK : Rat) * L2.lo)) = N3.frac (162214772251268586616222098861001187834305983600278696347170290985608308436341944616587044240385873467525346269195554606155663059037602428487468356882171617139629944417) (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4216818288198948630789260592208926034390741335893499646727598046796458098389110565854959435016183250801332859965081415345815811295876936 : Int) * 2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 + (58695702050012958805920642526757610365515034677321212348013722347344551589515407237243802706957195547631847248284488563448477414947929935041877790457 : Int) * 14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125) * (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) = (-7619594764549644271082135017401245229729169955827367633977287467620473271568703471218090030964295393302131090196742525689890270719944419842573208363031117470541 : Int) * 14478987893524672604249146114844546262348597775883834402899949471826822688846889950337908107089434353186184439273068077461651178173828125 * 2378441685363840081735181553019345847067564546981111293422608884756527455804937046114969956221820792523127899158732296003419816363656445435721442918400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) = N3.frac (-7619594764549644271082135017401245229729169955827367633977287467620473271568703471218090030964295393302131090196742525689890270719944419842573208363031117470541) (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821707338919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7619594764549644271082135017401245229729169955827367633977287467620473271568703471218090030964295393302131090196742525689890270719944419842573208363031117470541 : Int) * 821707338919 + (1 : Int) * 26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000) * (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) = (-7619594764517804639987418397111014326331188369231145547014661211617639366651430548684105684704833055014001868414176855000250884911929373952311980433431117470541 : Int) * 26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 * 821707338919 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) / q11EdgeS002G036082F02LogDown)) = N3.frac (-7619594764517804639987418397111014326331188369231145547014661211617639366651430548684105684704833055014001868414176855000250884911929373952311980433431117470541) (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7619594764517804639987418397111014326331188369231145547014661211617639366651430548684105684704833055014001868414176855000250884911929373952311980433431117470541 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000) * (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Int) = (162214772253852854343420958249117391434856928912883416799225777270262794603719086308315427669190751466309547189942950023617909482197000524775171045164441960672869552543 : Int) * 26162858539002240899086997083212804317743210016792224227648697732321802013854307507264669518440028717754406890746055256037617980000220899792935872102400000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) / q11EdgeS002G036082F02LogDown)) + ((q11EdgeS002G036082F02LogK : Rat) * L2.hi)) = N3.frac (162214772253852854343420958249117391434856928912883416799225777270262794603719086308315427669190751466309547189942950023617909482197000524775171045164441960672869552543) (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490398357922 : Int) * 51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 ≤ (162214772251268586616222098861001187834305983600278696347170290985608308436341944616587044240385873467525346269195554606155663059037602428487468356882171617139629944417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41772512214075835054221400111808462433640562692120767159741587382307109893237056305832456891189086256501128005473551454288205555523142861429759660580781264208073326592 rfl
  have hInt115 : (162214772251268586616222098861001187834305983600278696347170290985608308436341944616587044240385873467525346269195554606155663059037602428487468356882171617139629944417 : Int) * 1099511627776 < ((3490398357922 : Int)+1) * 51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9326820869912916701807891066341545999451644371926545784884775376133909665072138044293850762014094832862947953014837717660267061664788583478318214619218735791926673407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogK : Rat) * L2.lo))) = N3.frac (3490398357922) 1099511627776 := root129_rdn_cert (3490398357922 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490398357979 : Int)-1) * 51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 < (162214772253852854343420958249117391434856928912883416799225777270262794603719086308315427669190751466309547189942950023617909482197000524775171045164441960672869552543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21642274852107531394767465218609961258050321806437532172361848543326664594391431365074843044117048574519580296361377578797244554686547551347585428503777957462690234367 rfl
  have hInt119 : (162214772253852854343420958249117391434856928912883416799225777270262794603719086308315427669190751466309547189942950023617909482197000524775171045164441960672869552543 : Int) * 1099511627776 ≤ (3490398357979 : Int) * 51099333083988751756029291178150008433092207064047312944626362758441019558309194350126307653203181089364075958488389171948472617187931444908077875200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29457058231881220361261825959540047175041885257609780772264514215114354963917762985051464609086132514844495662127011593151228062501383893560492446696222042537309765632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) / q11EdgeS002G036082F02LogDown)) + ((q11EdgeS002G036082F02LogK : Rat) * L2.hi))) = N3.frac (3490398357979) 1099511627776 := root129_rup_cert (3490398357979 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082F02LogPositive.lo = N3.frac (1745199178961) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G036082F02LogPositive.hi = N3.frac (3490398357979) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490398357922 : Int) * 549755813888 = (1745199178961 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogK : Rat) * L2.lo))) = q11EdgeS002G036082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490398357979 : Int) * 1099511627776 = (3490398357979 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082F02LogY * q11EdgeS002G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F02LogY) * q11EdgeS002G036082F02LogP6) / ((1 : Rat) - (q11EdgeS002G036082F02LogY ^ 2))))) + ((q11EdgeS002G036082F02LogUp - q11EdgeS002G036082F02LogDown) / q11EdgeS002G036082F02LogDown)) + ((q11EdgeS002G036082F02LogK : Rat) * L2.hi))) = q11EdgeS002G036082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082F02LogValue : QI := ⟨((1745199178961 : Rat) / 549755813888), ((3490398357979 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F02LogValue_exact : logI q11EdgeS002G036082F02LogArgument = q11EdgeS002G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082F02LogArgument q11EdgeS002G036082F02LogK q11EdgeS002G036082F02LogPositive q11EdgeS002G036082F02LogValue q11EdgeS002G036082F02LogK_exact q11EdgeS002G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02LogArgument = N3.frac (607507392514791099202672866992146425065575801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (607507392514791099202672866992146425065575801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607507392514791099202672866992146425065575800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F02LogPositive.lo = N3.frac (1745199178961) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G036082F02LogPositive.hi = N3.frac (3490398357979) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082F02LogValue.lo = N3.frac (1745199178961) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G036082F02LogValue.hi = N3.frac (3490398357979) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745199178961 : Int) * 549755813888 = (1745199178961 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G036082F02LogPositive.lo = q11EdgeS002G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3490398357979 : Int) * 1099511627776 = (3490398357979 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082F02LogPositive.hi = q11EdgeS002G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082F02AtanMagnitude : Rat := ((24626308011312569823349 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082F02AtanReduced : Rat := ((1025839288950000000000 : Rat) / 24626308011312569823349)
def q11EdgeS002G036082F02AtanRatio : Rat := ((1025839288950000000000 : Rat) / 24626308011312569823349)
def q11EdgeS002G036082F02AtanDown : Rat := ((5725189429 : Rat) / 137438953472)
def q11EdgeS002G036082F02AtanUp : Rat := ((45801515433 : Rat) / 1099511627776)
def q11EdgeS002G036082F02AtanIndex : Nat := 0
theorem q11EdgeS002G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082F02AtanArgument = q11EdgeS002G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082F02AtanArgument = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (24626308011312569823349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24626308011312569823349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082F02AtanMagnitude = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24626308011312569823349 : Int) * 1025839288950000000000 = (24626308011312569823349 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082F02AtanArgument = q11EdgeS002G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082F02AtanMagnitude = q11EdgeS002G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G036082F02AtanMagnitude = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (24626308011312569823349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23600468722362569823348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (24626308011312569823349 : Int) = (1025839288950000000000 : Int) * 1 * (24626308011312569823349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082F02AtanMagnitude) = N3.frac (1025839288950000000000) (24626308011312569823349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082F02AtanReduced = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hInt14 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 24626308011312569823349 = (1025839288950000000000 : Int) * 24626308011312569823349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082F02AtanMagnitude) = q11EdgeS002G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082F02AtanIndex_exact : atIdx q11EdgeS002G036082F02AtanReduced = q11EdgeS002G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G036082F02AtanReduced = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24626308011312569823349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24626308011312569823348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1025839288950000000000 : Int) * 8 < (1 : Int) * 24626308011312569823349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16419593699712569823348 rfl
  have hBridge13 : q11EdgeS002G036082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082F02AtanIndex]
theorem q11EdgeS002G036082F02AtanRatio_exact : (q11EdgeS002G036082F02AtanReduced - (q11EdgeS002G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082F02AtanReduced * ((q11EdgeS002G036082F02AtanIndex : Rat) / 4)) = q11EdgeS002G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G036082F02AtanReduced = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 1 - (0 : Int) * 24626308011312569823349) * (24626308011312569823349 : Int) = (1025839288950000000000 : Int) * 24626308011312569823349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082F02AtanReduced - ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1025839288950000000000) (24626308011312569823349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24626308011312569823349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082F02AtanReduced * ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082F02AtanReduced * ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1025839288950000000000 : Int) * 1 * (24626308011312569823349 : Int) = (1025839288950000000000 : Int) * 24626308011312569823349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F02AtanReduced - ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F02AtanReduced * ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1025839288950000000000) (24626308011312569823349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082F02AtanRatio = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hInt35 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24626308011312569823349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1025839288950000000000 : Int) * 24626308011312569823349 = (1025839288950000000000 : Int) * 24626308011312569823349 := rfl
  have hBridge38 : ((q11EdgeS002G036082F02AtanReduced - ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F02AtanReduced * ((q11EdgeS002G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082F02AtanDown_exact : rdn q11EdgeS002G036082F02AtanRatio = q11EdgeS002G036082F02AtanDown := by
  have hBridge1 : q11EdgeS002G036082F02AtanRatio = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hInt2 : 0 < (24626308011312569823349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45801515432 : Int) * 24626308011312569823349 ≤ (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16671012535503262578232 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 < ((45801515432 : Int)+1) * 24626308011312569823349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7955295475809307245116 rfl
  have hBridge5 : (rdn q11EdgeS002G036082F02AtanRatio) = N3.frac (45801515432) 1099511627776 := root129_rdn_cert (45801515432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45801515432 : Int) * 137438953472 = (5725189429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082F02AtanRatio) = q11EdgeS002G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082F02AtanUp_exact : rup q11EdgeS002G036082F02AtanRatio = q11EdgeS002G036082F02AtanUp := by
  have hBridge1 : q11EdgeS002G036082F02AtanRatio = N3.frac (1025839288950000000000) (24626308011312569823349) := rfl
  have hInt2 : 0 < (24626308011312569823349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45801515433 : Int)-1) * 24626308011312569823349 < (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16671012535503262578231 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 ≤ (45801515433 : Int) * 24626308011312569823349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7955295475809307245117 rfl
  have hBridge5 : (rup q11EdgeS002G036082F02AtanRatio) = N3.frac (45801515433) 1099511627776 := root129_rup_cert (45801515433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F02AtanUp = N3.frac (45801515433) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45801515433 : Int) * 1099511627776 = (45801515433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082F02AtanRatio) = q11EdgeS002G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082F02AtanH0 : Rat := ((8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G036082F02AtanH1 : Rat := ((146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G036082F02AtanH2 : Rat := ((4665029286068739194428540898021700106847335058421184049494600286456077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G036082F02AtanH3 : Rat := ((35276773143877067577593280963591545112988639759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G036082F02AtanH4 : Rat := ((207489125100282989288255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F02AtanP1 : Rat := ((32777793997933346041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G036082F02AtanP2 : Rat := ((1074383779370955284529498166586250373681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G036082F02AtanP3 : Rat := ((35215930194942242408396910559356939142680123864266931946921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G036082F02AtanP4 : Rat := ((1154300505375417522003252777501375353638441785144083512513497838733112137489761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G036082F02AtanP5 : Rat := ((37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G036082F02AtanP6 : Rat := ((1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G036082F02AtanH6_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 6 0 = q11EdgeS002G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082F02AtanH5_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 5 1 = q11EdgeS002G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-32777793997933346041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH6)) = q11EdgeS002G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 5 0 q11EdgeS002G036082F02AtanH6 q11EdgeS002G036082F02AtanH5 q11EdgeS002G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e47b944d657b68f : q11EdgeS002G036082F02AtanH4 = N3.frac (207489125100282989288255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanH4_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 4 2 = q11EdgeS002G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH4 = N3.frac (207489125100282989288255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e47b944d657b68f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32777793997933346041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-32777793997933346041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH5) = N3.frac (-32777793997933346041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-32777793997933346041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207489125100282989288255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH5)) = N3.frac (207489125100282989288255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207489125100282989288255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207489125100282989288255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH5)) = q11EdgeS002G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 4 1 q11EdgeS002G036082F02AtanH5 q11EdgeS002G036082F02AtanH4 q11EdgeS002G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07de63da68cc38e6 : q11EdgeS002G036082F02AtanH3 = N3.frac (35276773143877067577593280963591545112988639759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanH3_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 3 3 = q11EdgeS002G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH3 = N3.frac (35276773143877067577593280963591545112988639759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07de63da68cc38e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH4 = N3.frac (207489125100282989288255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e47b944d657b68f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-32777793997933346041 : Int) * (207489125100282989288255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6801035799348496942756682897637073212048455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH4) = N3.frac (-6801035799348496942756682897637073212048455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6801035799348496942756682897637073212048455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35276773143877067577593280963591545112988639759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH4)) = N3.frac (35276773143877067577593280963591545112988639759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35276773143877067577593280963591545112988639759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35276773143877067577593280963591545112988639759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH4)) = q11EdgeS002G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 3 2 q11EdgeS002G036082F02AtanH4 q11EdgeS002G036082F02AtanH3 q11EdgeS002G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6723e8d631be574 : q11EdgeS002G036082F02AtanH2 = N3.frac (4665029286068739194428540898021700106847335058421184049494600286456077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanH2_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 2 4 = q11EdgeS002G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH2 = N3.frac (4665029286068739194428540898021700106847335058421184049494600286456077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b6723e8d631be574
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH3 = N3.frac (35276773143877067577593280963591545112988639759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07de63da68cc38e6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-32777793997933346041 : Int) * (35276773143877067577593280963591545112988639759 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1156294803021829999503893160890181472060042556794026571320037844119 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH3) = N3.frac (-1156294803021829999503893160890181472060042556794026571320037844119) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1156294803021829999503893160890181472060042556794026571320037844119 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665029286068739194428540898021700106847335058421184049494600286456077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH3)) = N3.frac (4665029286068739194428540898021700106847335058421184049494600286456077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665029286068739194428540898021700106847335058421184049494600286456077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665029286068739194428540898021700106847335058421184049494600286456077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH3)) = q11EdgeS002G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 2 3 q11EdgeS002G036082F02AtanH3 q11EdgeS002G036082F02AtanH2 q11EdgeS002G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5073110e0f8221e4 : q11EdgeS002G036082F02AtanH1 = N3.frac (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanH1_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 1 5 = q11EdgeS002G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH1 = N3.frac (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5073110e0f8221e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH2 = N3.frac (4665029286068739194428540898021700106847335058421184049494600286456077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b6723e8d631be574
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32777793997933346041 : Int) * (4665029286068739194428540898021700106847335058421184049494600286456077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-152909368933087201911799757873626078842529976200180768003334175996442614323011014388341157 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH2) = N3.frac (-152909368933087201911799757873626078842529976200180768003334175996442614323011014388341157) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-152909368933087201911799757873626078842529976200180768003334175996442614323011014388341157 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH2)) = N3.frac (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH2)) = q11EdgeS002G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 1 4 q11EdgeS002G036082F02AtanH2 q11EdgeS002G036082F02AtanH1 q11EdgeS002G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8de4eb268ea857d7 : q11EdgeS002G036082F02AtanH0 = N3.frac (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanH0_exact : hsum (-q11EdgeS002G036082F02AtanDown ^ 2) 0 6 = q11EdgeS002G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge8 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (-32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F02AtanH0 = N3.frac (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8de4eb268ea857d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F02AtanH1 = N3.frac (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5073110e0f8221e4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32777793997933346041 : Int) * (146895625172712627150591623374178359922060344691559592324793054511772957462342857463225656923 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4814914541108806488617932599414342133144667387963880913152331568055204994508978544652283698345019861209706291843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH1) = N3.frac (-4814914541108806488617932599414342133144667387963880913152331568055204994508978544652283698345019861209706291843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4814914541108806488617932599414342133144667387963880913152331568055204994508978544652283698345019861209706291843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH1)) = N3.frac (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F02AtanDown ^ 2)) * q11EdgeS002G036082F02AtanH1)) = q11EdgeS002G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F02AtanDown ^ 2) 0 5 q11EdgeS002G036082F02AtanH1 q11EdgeS002G036082F02AtanH0 q11EdgeS002G036082F02AtanH1_exact hBridge33
theorem q11EdgeS002G036082F02AtanP0_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58cefb7178c14530 : q11EdgeS002G036082F02AtanP1 = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP1_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP1 = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58cefb7178c14530
  have hBridge2 : q11EdgeS002G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP0 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32777793997933346041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (32777793997933346041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP0 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 0 q11EdgeS002G036082F02AtanP0 q11EdgeS002G036082F02AtanP1 q11EdgeS002G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53ce4001cf687bfb : q11EdgeS002G036082F02AtanP2 = N3.frac (1074383779370955284529498166586250373681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP2_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP2 = N3.frac (1074383779370955284529498166586250373681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_53ce4001cf687bfb
  have hBridge2 : q11EdgeS002G036082F02AtanP1 = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58cefb7178c14530
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32777793997933346041 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1074383779370955284529498166586250373681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP1 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (1074383779370955284529498166586250373681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1074383779370955284529498166586250373681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1074383779370955284529498166586250373681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP1 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 1 q11EdgeS002G036082F02AtanP1 q11EdgeS002G036082F02AtanP2 q11EdgeS002G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31523dae1aa678e1 : q11EdgeS002G036082F02AtanP3 = N3.frac (35215930194942242408396910559356939142680123864266931946921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP3_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP3 = N3.frac (35215930194942242408396910559356939142680123864266931946921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31523dae1aa678e1
  have hBridge2 : q11EdgeS002G036082F02AtanP2 = N3.frac (1074383779370955284529498166586250373681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_53ce4001cf687bfb
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1074383779370955284529498166586250373681 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (35215930194942242408396910559356939142680123864266931946921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP2 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (35215930194942242408396910559356939142680123864266931946921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35215930194942242408396910559356939142680123864266931946921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (35215930194942242408396910559356939142680123864266931946921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP2 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 2 q11EdgeS002G036082F02AtanP2 q11EdgeS002G036082F02AtanP3 q11EdgeS002G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7dcbbf2d6d256da : q11EdgeS002G036082F02AtanP4 = N3.frac (1154300505375417522003252777501375353638441785144083512513497838733112137489761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP4_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP4 = N3.frac (1154300505375417522003252777501375353638441785144083512513497838733112137489761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b7dcbbf2d6d256da
  have hBridge2 : q11EdgeS002G036082F02AtanP3 = N3.frac (35215930194942242408396910559356939142680123864266931946921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31523dae1aa678e1
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35215930194942242408396910559356939142680123864266931946921 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1154300505375417522003252777501375353638441785144083512513497838733112137489761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP3 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (1154300505375417522003252777501375353638441785144083512513497838733112137489761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1154300505375417522003252777501375353638441785144083512513497838733112137489761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1154300505375417522003252777501375353638441785144083512513497838733112137489761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP3 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 3 q11EdgeS002G036082F02AtanP3 q11EdgeS002G036082F02AtanP4 q11EdgeS002G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4eb5a564a4e27d7e : q11EdgeS002G036082F02AtanP5 = N3.frac (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP5_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP5 = N3.frac (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4eb5a564a4e27d7e
  have hBridge2 : q11EdgeS002G036082F02AtanP4 = N3.frac (1154300505375417522003252777501375353638441785144083512513497838733112137489761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b7dcbbf2d6d256da
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1154300505375417522003252777501375353638441785144083512513497838733112137489761 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP4 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP4 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 4 q11EdgeS002G036082F02AtanP4 q11EdgeS002G036082F02AtanP5 q11EdgeS002G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73fa0bd3d5b3b04e : q11EdgeS002G036082F02AtanP6 = N3.frac (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanP6_exact : (q11EdgeS002G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G036082F02AtanP6 = N3.frac (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_73fa0bd3d5b3b04e
  have hBridge2 : q11EdgeS002G036082F02AtanP5 = N3.frac (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4eb5a564a4e27d7e
  have hBridge3 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5725189429 : Int) * (5725189429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (32777793997933346041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F02AtanDown ^ 2) = (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanDown) := pow_two q11EdgeS002G036082F02AtanDown
  have hBridge10 : (q11EdgeS002G036082F02AtanDown ^ 2) = N3.frac (32777793997933346041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37835424176905788490903279467741924094737031811903118922104806800876524272183333423899833107386201 : Int) * (32777793997933346041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F02AtanP5 * (q11EdgeS002G036082F02AtanDown ^ 2)) = N3.frac (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F02AtanP5 * (q11EdgeS002G036082F02AtanDown ^ 2)) = q11EdgeS002G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F02AtanDown ^ 2) 5 q11EdgeS002G036082F02AtanP5 q11EdgeS002G036082F02AtanP6 q11EdgeS002G036082F02AtanP5_exact hBridge19
def q11EdgeS002G036082F02AtanSeries : QI := ⟨((11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Rat) / (45045 * 2 ^ 481)), ((11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G036082F02AtanShifted : QI := ⟨((11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Rat) / (45045 * 2 ^ 481)), ((11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G036082F02AtanPositive : QI := ⟨((8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G036082F02AtanValue : QI := ⟨((840666887717 : Rat) / 549755813888), ((420333443859 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_58342eb361abe5ef : q11EdgeS002G036082F02AtanSeries.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ea78fd8d25625b5 : q11EdgeS002G036082F02AtanSeries.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanSeries_exact : atser q11EdgeS002G036082F02AtanRatio = q11EdgeS002G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082F02AtanRatio q11EdgeS002G036082F02AtanDown q11EdgeS002G036082F02AtanUp q11EdgeS002G036082F02AtanH0 q11EdgeS002G036082F02AtanP6 q11EdgeS002G036082F02AtanSeries
    q11EdgeS002G036082F02AtanDown_exact q11EdgeS002G036082F02AtanUp_exact q11EdgeS002G036082F02AtanH0_exact q11EdgeS002G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02AtanDown = N3.frac (5725189429) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G036082F02AtanUp = N3.frac (45801515433) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082F02AtanH0 = N3.frac (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8de4eb268ea857d7
  have hBridge7 : q11EdgeS002G036082F02AtanP6 = N3.frac (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_73fa0bd3d5b3b04e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5725189429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5725189429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5725189429 : Int) * (8328189935953695299379721541704639724920157125346580351535629201983667569556140116215505954410555901488580698152317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (47680464984026283361495772027530985993366351443053269789910888224060599399872935615399846176077870573215987577275085120256993 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) = N3.frac (47680464984026283361495772027530985993366351443053269789910888224060599399872935615399846176077870573215987577275085120256993) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5725189429 : Int) * (1240161739495044763396751904163332535142834652681341402128274879684114020441663639644636126633965159509775035561380241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) = N3.frac (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat)) = N3.frac (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((47680464984026283361495772027530985993366351443053269789910888224060599399872935615399846176077870573215987577275085120256993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) - ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat))) = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((47680464984026283361495772027530985993366351443053269789910888224060599399872935615399846176077870573215987577275085120256993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7100160881207282077280890134651532519611527958626102301004837443173736449063302580867136068756282683579662855764113236422672389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11708560745866684678505102946034768164215789943927587520299333849699610022756141777956357299039440687789470371960650807206016850691390008072575386541 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) + ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat))) = N3.frac (11708560745866684678505102946034768164215789943927587520299333849699610022756141777956357299039440687789470371960650807206016850691390008072575386541) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45801515433 : Int) * 137438953472 - (5725189429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G036082F02AtanUp - q11EdgeS002G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11708560745866684678505102946034768164215789943927587520299333849699610022756141777956357299039440687789470371960650807206016850691390008072575386541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) + ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F02AtanUp - q11EdgeS002G036082F02AtanDown)) = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082F02AtanSeries.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58342eb361abe5ef
  have hBridge52 : q11EdgeS002G036082F02AtanSeries.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ea78fd8d25625b5
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) - ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat))) = q11EdgeS002G036082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanH0) + ((q11EdgeS002G036082F02AtanDown * q11EdgeS002G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F02AtanUp - q11EdgeS002G036082F02AtanDown)) = q11EdgeS002G036082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d6541315496d49a : q11EdgeS002G036082F02AtanShifted.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfbfebc8a1132c3d : q11EdgeS002G036082F02AtanShifted.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanShifted_exact : atanS q11EdgeS002G036082F02AtanReduced = q11EdgeS002G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082F02AtanReduced q11EdgeS002G036082F02AtanRatio q11EdgeS002G036082F02AtanIndex q11EdgeS002G036082F02AtanSeries q11EdgeS002G036082F02AtanShifted
    q11EdgeS002G036082F02AtanIndex_exact q11EdgeS002G036082F02AtanRatio_exact q11EdgeS002G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02AtanSeries.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58342eb361abe5ef
  have hBridge5 : q11EdgeS002G036082F02AtanSeries.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ea78fd8d25625b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082F02AtanSeries.lo) = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082F02AtanSeries.hi) = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082F02AtanShifted.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d6541315496d49a
  have hBridge17 : q11EdgeS002G036082F02AtanShifted.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bfbfebc8a1132c3d
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082F02AtanSeries.lo) = q11EdgeS002G036082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082F02AtanSeries.hi) = q11EdgeS002G036082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_60716dafd7683ad8 : q11EdgeS002G036082F02AtanPositive.lo = N3.frac (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b27e41bbe919e46 : q11EdgeS002G036082F02AtanPositive.hi = N3.frac (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F02AtanPositive_exact : atanP q11EdgeS002G036082F02AtanMagnitude = q11EdgeS002G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082F02AtanMagnitude q11EdgeS002G036082F02AtanReduced q11EdgeS002G036082F02AtanShifted q11EdgeS002G036082F02AtanPositive
    q11EdgeS002G036082F02AtanReduced_exact q11EdgeS002G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02AtanMagnitude = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (24626308011312569823349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23600468722362569823348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082F02AtanShifted.lo = N3.frac (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d6541315496d49a
  have hBridge24 : q11EdgeS002G036082F02AtanShifted.hi = N3.frac (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bfbfebc8a1132c3d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11708560746122469446754287417790973562077627164630398263206835740522889132303734721183451122916224093097294432981623836782222006824328024716020286381 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F02AtanShifted.hi) = N3.frac (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11708560745866684629300988039268303368659221310792467159391445096420721076792618296762363707030753802380217415479611809998953260246085279663455730771 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F02AtanShifted.lo) = N3.frac (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082F02AtanPositive.lo = N3.frac (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_60716dafd7683ad8
  have hBridge46 : q11EdgeS002G036082F02AtanPositive.hi = N3.frac (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b27e41bbe919e46
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F02AtanShifted.hi) = q11EdgeS002G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F02AtanShifted.lo) = q11EdgeS002G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082F02AtanValue_exact : atanI q11EdgeS002G036082F02AtanArgument = q11EdgeS002G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082F02AtanArgument q11EdgeS002G036082F02AtanMagnitude q11EdgeS002G036082F02AtanPositive q11EdgeS002G036082F02AtanValue
    q11EdgeS002G036082F02AtanMagnitude_exact q11EdgeS002G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02AtanArgument = N3.frac (24626308011312569823349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (24626308011312569823349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24626308011312569823349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F02AtanPositive.lo = N3.frac (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_60716dafd7683ad8
  have hBridge10 : q11EdgeS002G036082F02AtanPositive.hi = N3.frac (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b27e41bbe919e46
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681333775434 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4940279171585738843229245504101296616326197384783134062483241441948364279807536449092796080830481477218841102089341759666002230351213811911457337393967892858404864 rfl
  have hInt13 : (8202735330565407349729131035454163452318599343868464469205996930031648191086778972261026147122442933961609886184286054993696399581800784750111229218601791705981639 : Int) * 1099511627776 < ((1681333775434 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 423916211447398289895451121266179894387212166316399990954972869511172080938326220215644639250656974963715207128636196279030044447123773981099462606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G036082F02AtanPositive.lo) = N3.frac (1681333775434) 1099511627776 := root129_rdn_cert (1681333775434 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681333775436 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4940280232960794679316639400360612816211877498289869402448497238456288171315066315584526336871718300884150604569558125266707927999673119507009243411404597911093247 rfl
  have hInt17 : (8202735330570286057974589466946253847178757240406212097727722521261384601426432438998474574621009250838980127380479024987139178888248392903183950628489780904975673 : Int) * 1099511627776 ≤ (1681333775436 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 423915150072342453808057225006863694501532052809664650989717073003248189430796353723914383209420151298405704648419830678324346798664466385547556588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G036082F02AtanPositive.hi) = N3.frac (1681333775436) 1099511627776 := root129_rup_cert (1681333775436 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082F02AtanValue.lo = N3.frac (840666887717) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G036082F02AtanValue.hi = N3.frac (420333443859) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681333775434 : Int) * 549755813888 = (840666887717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082F02AtanPositive.lo) = q11EdgeS002G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681333775436 : Int) * 274877906944 = (420333443859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082F02AtanPositive.hi) = q11EdgeS002G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082F02 : EV := ⟨⟨((3497065170379 : Rat) / 1099511627776), ((437133146315 : Rat) / 137438953472)⟩, ⟨((1745199178961 : Rat) / 1099511627776), ((3490398357979 : Rat) / 2199023255552)⟩, ⟨((840666887717 : Rat) / 549755813888), ((420333443859 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G036082F02AtU_exact : edge q11EdgeS002G036082F02U q11EdgeS002G036082Y = q11EdgeS002G036082F02 := by
  refine q11Edge082_exact q11EdgeS002G036082F02U q11EdgeS002G036082Y q11EdgeS002G036082F02LogArgument q11EdgeS002G036082F02AtanArgument q11EdgeS002G036082F02LogValue q11EdgeS002G036082F02AtanValue q11EdgeS002G036082F02
    q11EdgeS002G036082F02LogArgument_exact q11EdgeS002G036082F02AtanArgument_exact q11EdgeS002G036082F02LogValue_exact q11EdgeS002G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F02U = N3.frac (24626308011312569823349) (5040134484344442005000) := rfl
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
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (24626308011312569823349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24626308011312569823349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082F02LogValue.lo = N3.frac (1745199178961) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G036082F02LogValue.hi = N3.frac (3490398357979) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745199178961 : Int) * (1099511627776 : Int) = (1745199178961 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) = N3.frac (1745199178961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3490398357979 : Int) * (2199023255552 : Int) = (3490398357979 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) = N3.frac (3490398357979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082F02AtanValue.lo = N3.frac (840666887717) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G036082F02AtanValue.hi = N3.frac (420333443859) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745199178961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645687551185 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (645687551185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24626308011312569823349 : Int) * (645687551185 : Int) * (1108337294218301563435195826176000 : Int) = (3180180102910392097369508769123713 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (3180180102910392097369508769123713) (1108337294218301563435195826176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (840666887717 : Int) * (4329442555540240482168733696 : Int) = (1347483003655338701292421875 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.lo) = N3.frac (1347483003655338701292421875) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3180180102910392097369508769123713 : Int) * 4329442555540240482168733696 + (1347483003655338701292421875 : Int) * 1108337294218301563435195826176000) * (1108337294218301563435195826176000 : Int) = (3525135751846158804900368769123713 : Int) * 1108337294218301563435195826176000 * 4329442555540240482168733696 := rfl
  have hBridge57 : ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.lo)) = N3.frac (3525135751846158804900368769123713) (1108337294218301563435195826176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3490398357979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291375102427 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (1291375102427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24626308011312569823349 : Int) * (1291375102427 : Int) * (11083372942183015634351958261760000 : Int) = (31801801030507620530339904171168023 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (31801801030507620530339904171168023) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (420333443859 : Int) * (2164721277770120241084366848 : Int) = (673741501828470787590703125 : Int) * 1008026896868888401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.hi) = N3.frac (673741501828470787590703125) (2164721277770120241084366848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31801801030507620530339904171168023 : Int) * 2164721277770120241084366848 + (673741501828470787590703125 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (35251357519869390962804304171168023 : Int) * 11083372942183015634351958261760000 * 2164721277770120241084366848 := rfl
  have hBridge77 : ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.hi)) = N3.frac (35251357519869390962804304171168023) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1108337294218301563435195826176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3497065170379 : Int) * 1108337294218301563435195826176000 ≤ (3525135751846158804900368769123713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 819056154494102450484101710348288 rfl
  have hInt80 : (3525135751846158804900368769123713 : Int) * 1099511627776 < ((3497065170379 : Int)+1) * 1108337294218301563435195826176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289281139724199112951094115827711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.lo))) = N3.frac (3497065170379) 1099511627776 := root129_rdn_cert (3497065170379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3497065170520 : Int)-1) * 11083372942183015634351958261760000 < (35251357519869390962804304171168023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4414022980030476256674258876366847 rfl
  have hInt84 : (35251357519869390962804304171168023 : Int) * 1099511627776 ≤ (3497065170520 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6669349962152539377677699385393152 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.hi))) = N3.frac (3497065170520) 1099511627776 := root129_rup_cert (3497065170520 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082F02.g.lo = N3.frac (3497065170379) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3497065170379 : Int) * 1099511627776 = (3497065170379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.lo))) = q11EdgeS002G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082F02.g.hi = N3.frac (437133146315) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3497065170520 : Int) * 137438953472 = (437133146315 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F02AtanValue.hi))) = q11EdgeS002G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082F02.l.lo = N3.frac (1745199178961) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745199178961 : Int) * 1099511627776 = (1745199178961 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.lo) = q11EdgeS002G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082F02.l.hi = N3.frac (3490398357979) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3490398357979 : Int) * 2199023255552 = (3490398357979 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F02LogValue.hi) = q11EdgeS002G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082F02.a.lo = N3.frac (840666887717) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840666887717 : Int) * 549755813888 = (840666887717 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G036082F02AtanValue.lo = q11EdgeS002G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082F02.a.hi = N3.frac (420333443859) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420333443859 : Int) * 274877906944 = (420333443859 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G036082F02AtanValue.hi = q11EdgeS002G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082F02_exact : edge (q11EdgeS002G036082X + frequencyEdge 2) q11EdgeS002G036082Y = q11EdgeS002G036082F02 := by
  rw [q11EdgeS002G036082F02U_exact]
  exact q11EdgeS002G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
