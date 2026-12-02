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
def q11EdgeS002G036082F01U : Rat := ((19586173526968127818349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082F01LogArgument : Rat := ((384670539675260553160102413129809194341085801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082F01AtanArgument : Rat := ((19586173526968127818349 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082F01U_exact : q11EdgeS002G036082X + frequencyEdge 1 = q11EdgeS002G036082F01U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 2 + (3 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (19586173526968127818349 : Int) * 5040134484344442005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G036082X + frequencyEdge 1) = N3.frac (19586173526968127818349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082F01U = N3.frac (19586173526968127818349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19586173526968127818349 : Int) * 5040134484344442005000 = (19586173526968127818349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X + frequencyEdge 1) = q11EdgeS002G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082F01LogArgument_exact : q11EdgeS002G036082F01U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082F01LogArgument := by
  have hBridge1 : q11EdgeS002G036082F01U = N3.frac (19586173526968127818349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19586173526968127818349 : Int) * (19586173526968127818349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (383618193428507111567999913129809194341085801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082F01U * q11EdgeS002G036082F01U) = N3.frac (383618193428507111567999913129809194341085801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01U ^ 2) = (q11EdgeS002G036082F01U * q11EdgeS002G036082F01U) := pow_two q11EdgeS002G036082F01U
  have hBridge8 : (q11EdgeS002G036082F01U ^ 2) = N3.frac (383618193428507111567999913129809194341085801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((383618193428507111567999913129809194341085801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082F01U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082F01LogArgument = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 = (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082F01U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082F01AtanArgument_exact : q11EdgeS002G036082F01U / q11EdgeS002G036082Y = q11EdgeS002G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G036082F01U = N3.frac (19586173526968127818349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19586173526968127818349 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (19586173526968127818349 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082F01U / q11EdgeS002G036082Y) = N3.frac (19586173526968127818349) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082F01AtanArgument = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19586173526968127818349 : Int) * 1025839288950000000000 = (19586173526968127818349 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082F01U / q11EdgeS002G036082Y) = q11EdgeS002G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082F01LogK : Int := 4
def q11EdgeS002G036082F01LogDown : Rat := ((1040601676331 : Rat) / 1099511627776)
def q11EdgeS002G036082F01LogUp : Rat := ((260150419083 : Rat) / 274877906944)
def q11EdgeS002G036082F01LogY : Rat := ((-58909951445 : Rat) / 2140113304107)
theorem q11EdgeS002G036082F01LogK_exact : logRed q11EdgeS002G036082F01LogArgument = q11EdgeS002G036082F01LogK := by
  have hBridge1 : q11EdgeS002G036082F01LogArgument = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (50339766361277916790763840204315583554201 : Int) * 384670539675260553160102413129809194341085801 + (-762282365200911139240059678713944711812043 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082F01LogArgument.num = (384670539675260553160102413129809194341085801 : Int) ∧ q11EdgeS002G036082F01LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (50339766361277916790763840204315583554201) (-762282365200911139240059678713944711812043) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384670539675260553160102413129809194341085801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384670539675260553160102413129809194341085801 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384670539675260553160102413129809194341085801 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (384670539675260553160102413129809194341085801 : Int) * 1 * (406447289924448228966333458156934720400000000 : Int) = (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082F01LogArgument / pow2z (4 : Int)) = N3.frac (384670539675260553160102413129809194341085801) (406447289924448228966333458156934720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (406447289924448228966333458156934720400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406447289924448228966333458156934720399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384670539675260553160102413129809194341085801 : Int) * 3 ≤ (4 : Int) * 406447289924448228966333458156934720400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471777540672011256385026593238311298576742597 rfl
  have hBridge42 : (q11EdgeS002G036082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (406447289924448228966333458156934720400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406447289924448228966333458156934720399999999 rfl
  have hInt45 : (2 : Int) * 406447289924448228966333458156934720400000000 ≤ (384670539675260553160102413129809194341085801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341117039176885201547640323075558142223257403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384670539675260553160102413129809194341085801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G036082F01LogDown_exact : rdn (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK) = q11EdgeS002G036082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogArgument = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406447289924448228966333458156934720400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384670539675260553160102413129809194341085801 : Int) * 1 * (406447289924448228966333458156934720400000000 : Int) = (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK) = N3.frac (384670539675260553160102413129809194341085801) (406447289924448228966333458156934720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406447289924448228966333458156934720400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040601676331 : Int) * 406447289924448228966333458156934720400000000 ≤ (384670539675260553160102413129809194341085801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245327839395677078383626337481593960390808576 rfl
  have hInt18 : (384670539675260553160102413129809194341085801 : Int) * 1099511627776 < ((1040601676331 : Int)+1) * 406447289924448228966333458156934720400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161119450528771150582707120675340760009191423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK)) = N3.frac (1040601676331) 1099511627776 := root129_rdn_cert (1040601676331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F01LogDown = N3.frac (1040601676331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040601676331 : Int) * 1099511627776 = (1040601676331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK)) = q11EdgeS002G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F01LogUp_exact : rup (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK) = q11EdgeS002G036082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogArgument = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406447289924448228966333458156934720400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384670539675260553160102413129809194341085801 : Int) * 1 * (406447289924448228966333458156934720400000000 : Int) = (384670539675260553160102413129809194341085801 : Int) * 25402955620278014310395841134808420025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK) = N3.frac (384670539675260553160102413129809194341085801) (406447289924448228966333458156934720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406447289924448228966333458156934720400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040601676332 : Int)-1) * 406447289924448228966333458156934720400000000 < (384670539675260553160102413129809194341085801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245327839395677078383626337481593960390808575 rfl
  have hInt18 : (384670539675260553160102413129809194341085801 : Int) * 1099511627776 ≤ (1040601676332 : Int) * 406447289924448228966333458156934720400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161119450528771150582707120675340760009191424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK)) = N3.frac (1040601676332) 1099511627776 := root129_rup_cert (1040601676332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F01LogUp = N3.frac (260150419083) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040601676332 : Int) * 274877906944 = (260150419083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082F01LogArgument / pow2z q11EdgeS002G036082F01LogK)) = q11EdgeS002G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F01LogY_exact : logCoordinate q11EdgeS002G036082F01LogDown = q11EdgeS002G036082F01LogY := by
  have hBridge1 : q11EdgeS002G036082F01LogDown = N3.frac (1040601676331) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1040601676331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-58909951445 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082F01LogDown - (1 : Rat)) = N3.frac (-58909951445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1040601676331 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2140113304107 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082F01LogDown + (1 : Rat)) = N3.frac (2140113304107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58909951445 : Int) * 1099511627776 * (2140113304107 : Int) = (-58909951445 : Int) * 1099511627776 * (2140113304107 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082F01LogDown - (1 : Rat)) / (q11EdgeS002G036082F01LogDown + (1 : Rat))) = N3.frac (-58909951445) (2140113304107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082F01LogDown = ((q11EdgeS002G036082F01LogDown - (1 : Rat)) / (q11EdgeS002G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082F01LogDown = N3.frac (-58909951445) (2140113304107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt23 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58909951445 : Int) * 2140113304107 = (-58909951445 : Int) * 2140113304107 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082F01LogDown = q11EdgeS002G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082F01LogH0 : Rat := ((155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148 : Rat) / 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173)
def q11EdgeS002G036082F01LogH1 : Rat := ((11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199 : Rat) / 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477)
def q11EdgeS002G036082F01LogH2 : Rat := ((7401955179101241387512775087544144323751906606583698833884792459689181457248 : Rat) / 36989744411846076069798035271908046035678710214744582485055306239243463141865)
def q11EdgeS002G036082F01LogH3 : Rat := ((230885031919127379067012149268649500486364686043911 : Rat) / 1615242720604266879843533728520723465263908099305277)
def q11EdgeS002G036082F01LogH4 : Rat := ((5601351993331873068003796 : Rat) / 50380934498573587293741939)
def q11EdgeS002G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F01LogP1 : Rat := ((3470382379252257588025 : Rat) / 4580084954415780663067449)
def q11EdgeS002G036082F01LogP2 : Rat := ((12043553858224560217965636713666190623400625 : Rat) / 20977178189665803634331606863905499548881923367601)
def q11EdgeS002G036082F01LogP3 : Rat := ((41795737093158055852977255248022996217227374859235787785777515625 : Rat) / 96077258212587210570903987719241678014749896661674240220922873348684319849)
def q11EdgeS002G036082F01LogP4 : Rat := ((145047189535955690322917157200094557083100592123410959872939060760998163365839250390625 : Rat) / 440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201)
def q11EdgeS002G036082F01LogP5 : Rat := ((503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625 : Rat) / 2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249)
def q11EdgeS002G036082F01LogP6 : Rat := ((1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625 : Rat) / 9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801)
theorem q11EdgeS002G036082F01LogH6_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 6 0 = q11EdgeS002G036082F01LogH6 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082F01LogH5_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 5 1 = q11EdgeS002G036082F01LogH5 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4580084954415780663067449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH6)) = q11EdgeS002G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 5 0 q11EdgeS002G036082F01LogH6 q11EdgeS002G036082F01LogH5 q11EdgeS002G036082F01LogH6_exact hBridge32
theorem q11EdgeS002G036082F01LogH4_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 4 2 = q11EdgeS002G036082F01LogH4 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH4 = N3.frac (5601351993331873068003796) (50380934498573587293741939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (1 : Int) * (50380934498573587293741939 : Int) = (3470382379252257588025 : Int) * 4580084954415780663067449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH5) = N3.frac (3470382379252257588025) (50380934498573587293741939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50380934498573587293741939 + (3470382379252257588025 : Int) * 9) * (50380934498573587293741939 : Int) = (5601351993331873068003796 : Int) * 9 * 50380934498573587293741939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH5)) = N3.frac (5601351993331873068003796) (50380934498573587293741939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5601351993331873068003796 : Int) * 50380934498573587293741939 = (5601351993331873068003796 : Int) * 50380934498573587293741939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH5)) = q11EdgeS002G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 4 1 q11EdgeS002G036082F01LogH5 q11EdgeS002G036082F01LogH4 q11EdgeS002G036082F01LogH5_exact hBridge32
theorem q11EdgeS002G036082F01LogH3_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 3 3 = q11EdgeS002G036082F01LogH3 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH3 = N3.frac (230885031919127379067012149268649500486364686043911) (1615242720604266879843533728520723465263908099305277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH4 = N3.frac (5601351993331873068003796) (50380934498573587293741939) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50380934498573587293741939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230748960086323839977647675502960495037701157043611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (5601351993331873068003796 : Int) * (230748960086323839977647675502960495037701157043611 : Int) = (19438833257648441337781966527000778380504142900 : Int) * 4580084954415780663067449 * 50380934498573587293741939 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH4) = N3.frac (19438833257648441337781966527000778380504142900) (230748960086323839977647675502960495037701157043611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230748960086323839977647675502960495037701157043611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1615242720604266879843533728520723465263908099305277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230748960086323839977647675502960495037701157043611 + (19438833257648441337781966527000778380504142900 : Int) * 7) * (1615242720604266879843533728520723465263908099305277 : Int) = (230885031919127379067012149268649500486364686043911 : Int) * 7 * 230748960086323839977647675502960495037701157043611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH4)) = N3.frac (230885031919127379067012149268649500486364686043911) (1615242720604266879843533728520723465263908099305277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1615242720604266879843533728520723465263908099305277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1615242720604266879843533728520723465263908099305277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230885031919127379067012149268649500486364686043911 : Int) * 1615242720604266879843533728520723465263908099305277 = (230885031919127379067012149268649500486364686043911 : Int) * 1615242720604266879843533728520723465263908099305277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH4)) = q11EdgeS002G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 3 2 q11EdgeS002G036082F01LogH4 q11EdgeS002G036082F01LogH3 q11EdgeS002G036082F01LogH4_exact hBridge32
theorem q11EdgeS002G036082F01LogH2_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 2 4 = q11EdgeS002G036082F01LogH2 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH2 = N3.frac (7401955179101241387512775087544144323751906606583698833884792459689181457248) (36989744411846076069798035271908046035678710214744582485055306239243463141865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH3 = N3.frac (230885031919127379067012149268649500486364686043911) (1615242720604266879843533728520723465263908099305277) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1615242720604266879843533728520723465263908099305277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7397948882369215213959607054381609207135742042948916497011061247848692628373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (230885031919127379067012149268649500486364686043911 : Int) * (7397948882369215213959607054381609207135742042948916497011061247848692628373 : Int) = (801259346405234710633606632507023323232912726956467374746242368097765775 : Int) * 4580084954415780663067449 * 1615242720604266879843533728520723465263908099305277 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH3) = N3.frac (801259346405234710633606632507023323232912726956467374746242368097765775) (7397948882369215213959607054381609207135742042948916497011061247848692628373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7397948882369215213959607054381609207135742042948916497011061247848692628373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36989744411846076069798035271908046035678710214744582485055306239243463141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7397948882369215213959607054381609207135742042948916497011061247848692628373 + (801259346405234710633606632507023323232912726956467374746242368097765775 : Int) * 5) * (36989744411846076069798035271908046035678710214744582485055306239243463141865 : Int) = (7401955179101241387512775087544144323751906606583698833884792459689181457248 : Int) * 5 * 7397948882369215213959607054381609207135742042948916497011061247848692628373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH3)) = N3.frac (7401955179101241387512775087544144323751906606583698833884792459689181457248) (36989744411846076069798035271908046035678710214744582485055306239243463141865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36989744411846076069798035271908046035678710214744582485055306239243463141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36989744411846076069798035271908046035678710214744582485055306239243463141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7401955179101241387512775087544144323751906606583698833884792459689181457248 : Int) * 36989744411846076069798035271908046035678710214744582485055306239243463141865 = (7401955179101241387512775087544144323751906606583698833884792459689181457248 : Int) * 36989744411846076069798035271908046035678710214744582485055306239243463141865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH3)) = q11EdgeS002G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 2 3 q11EdgeS002G036082F01LogH3 q11EdgeS002G036082F01LogH2 q11EdgeS002G036082F01LogH3_exact hBridge32
theorem q11EdgeS002G036082F01LogH1_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 1 5 = q11EdgeS002G036082F01LogH1 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH1 = N3.frac (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199) (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH2 = N3.frac (7401955179101241387512775087544144323751906606583698833884792459689181457248) (36989744411846076069798035271908046035678710214744582485055306239243463141865) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36989744411846076069798035271908046035678710214744582485055306239243463141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (7401955179101241387512775087544144323751906606583698833884792459689181457248 : Int) * (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) = (5137522965113587305679816268180131568647936384592780900165699664259237206555180197716787026851040 : Int) * 4580084954415780663067449 * 36989744411846076069798035271908046035678710214744582485055306239243463141865 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH2) = N3.frac (5137522965113587305679816268180131568647936384592780900165699664259237206555180197716787026851040) (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 + (5137522965113587305679816268180131568647936384592780900165699664259237206555180197716787026851040 : Int) * 3) * (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) = (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199 : Int) * 3 * 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH2)) = N3.frac (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199) (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199 : Int) * 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 = (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199 : Int) * 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH2)) = q11EdgeS002G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 1 4 q11EdgeS002G036082F01LogH2 q11EdgeS002G036082F01LogH1 q11EdgeS002G036082F01LogH2_exact hBridge32
theorem q11EdgeS002G036082F01LogH0_exact : hsum (q11EdgeS002G036082F01LogY ^ 2) 0 6 = q11EdgeS002G036082F01LogH0 := by
  have hBridge1 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt2 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge6 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge8 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F01LogH0 = N3.frac (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148) (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F01LogH1 = N3.frac (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199) (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477) := rfl
  have hInt19 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3470382379252257588025 : Int) * (11299548979523874442603964016315580657290949814350040299429872777716932573390864051749811793823561199 : Int) * (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) = (39213755672037482646766286277565876879275410235729260323910576932996355142166259261942226627116754123895342561475717041975 : Int) * 4580084954415780663067449 * 33883234369676282565894852600142201577166905633896342555589121234158020008552926614656285020390130477 := rfl
  have hBridge23 : ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH1) = N3.frac (39213755672037482646766286277565876879275410235729260323910576932996355142166259261942226627116754123895342561475717041975) (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 + (39213755672037482646766286277565876879275410235729260323910576932996355142166259261942226627116754123895342561475717041975 : Int) * 1) * (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) = (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148 : Int) * 1 * 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH1)) = N3.frac (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148) (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148 : Int) * 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 = (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148 : Int) * 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F01LogY ^ 2) * q11EdgeS002G036082F01LogH1)) = q11EdgeS002G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 0 5 q11EdgeS002G036082F01LogH1 q11EdgeS002G036082F01LogH0 q11EdgeS002G036082F01LogH1_exact hBridge32
theorem q11EdgeS002G036082F01LogP0_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F01LogP0 := by
  have hBridge1 : q11EdgeS002G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082F01LogP1_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F01LogP1 := by
  have hBridge1 : q11EdgeS002G036082F01LogP1 = N3.frac (3470382379252257588025) (4580084954415780663067449) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3470382379252257588025 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 1 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP0 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3470382379252257588025 : Int) * 4580084954415780663067449 = (3470382379252257588025 : Int) * 4580084954415780663067449 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP0 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 0 q11EdgeS002G036082F01LogP0 q11EdgeS002G036082F01LogP1 q11EdgeS002G036082F01LogP0_exact hBridge19
theorem q11EdgeS002G036082F01LogP2_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F01LogP2 := by
  have hBridge1 : q11EdgeS002G036082F01LogP2 = N3.frac (12043553858224560217965636713666190623400625) (20977178189665803634331606863905499548881923367601) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP1 = N3.frac (3470382379252257588025) (4580084954415780663067449) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20977178189665803634331606863905499548881923367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3470382379252257588025 : Int) * (3470382379252257588025 : Int) * (20977178189665803634331606863905499548881923367601 : Int) = (12043553858224560217965636713666190623400625 : Int) * 4580084954415780663067449 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP1 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (12043553858224560217965636713666190623400625) (20977178189665803634331606863905499548881923367601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20977178189665803634331606863905499548881923367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20977178189665803634331606863905499548881923367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12043553858224560217965636713666190623400625 : Int) * 20977178189665803634331606863905499548881923367601 = (12043553858224560217965636713666190623400625 : Int) * 20977178189665803634331606863905499548881923367601 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP1 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 1 q11EdgeS002G036082F01LogP1 q11EdgeS002G036082F01LogP2 q11EdgeS002G036082F01LogP1_exact hBridge19
theorem q11EdgeS002G036082F01LogP3_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F01LogP3 := by
  have hBridge1 : q11EdgeS002G036082F01LogP3 = N3.frac (41795737093158055852977255248022996217227374859235787785777515625) (96077258212587210570903987719241678014749896661674240220922873348684319849) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP2 = N3.frac (12043553858224560217965636713666190623400625) (20977178189665803634331606863905499548881923367601) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (20977178189665803634331606863905499548881923367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96077258212587210570903987719241678014749896661674240220922873348684319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12043553858224560217965636713666190623400625 : Int) * (3470382379252257588025 : Int) * (96077258212587210570903987719241678014749896661674240220922873348684319849 : Int) = (41795737093158055852977255248022996217227374859235787785777515625 : Int) * 20977178189665803634331606863905499548881923367601 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP2 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (41795737093158055852977255248022996217227374859235787785777515625) (96077258212587210570903987719241678014749896661674240220922873348684319849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96077258212587210570903987719241678014749896661674240220922873348684319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96077258212587210570903987719241678014749896661674240220922873348684319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41795737093158055852977255248022996217227374859235787785777515625 : Int) * 96077258212587210570903987719241678014749896661674240220922873348684319849 = (41795737093158055852977255248022996217227374859235787785777515625 : Int) * 96077258212587210570903987719241678014749896661674240220922873348684319849 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP2 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 2 q11EdgeS002G036082F01LogP2 q11EdgeS002G036082F01LogP3 q11EdgeS002G036082F01LogP2_exact hBridge19
theorem q11EdgeS002G036082F01LogP4_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F01LogP4 := by
  have hBridge1 : q11EdgeS002G036082F01LogP4 = N3.frac (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625) (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP3 = N3.frac (41795737093158055852977255248022996217227374859235787785777515625) (96077258212587210570903987719241678014749896661674240220922873348684319849) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (96077258212587210570903987719241678014749896661674240220922873348684319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41795737093158055852977255248022996217227374859235787785777515625 : Int) * (3470382379252257588025 : Int) * (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 : Int) = (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625 : Int) * 96077258212587210570903987719241678014749896661674240220922873348684319849 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP3 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625) (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625 : Int) * 440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 = (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625 : Int) * 440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP3 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 3 q11EdgeS002G036082F01LogP3 q11EdgeS002G036082F01LogP4 q11EdgeS002G036082F01LogP3_exact hBridge19
theorem q11EdgeS002G036082F01LogP5_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F01LogP5 := by
  have hBridge1 : q11EdgeS002G036082F01LogP5 = N3.frac (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625) (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP4 = N3.frac (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625) (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145047189535955690322917157200094557083100592123410959872939060760998163365839250390625 : Int) * (3470382379252257588025 : Int) * (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 : Int) = (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625 : Int) * 440042004800990682673959124677171449054115657583069383838819756287766493617570475515016688576495201 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP4 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625) (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625 : Int) * 2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 = (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625 : Int) * 2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP4 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 4 q11EdgeS002G036082F01LogP4 q11EdgeS002G036082F01LogP5 q11EdgeS002G036082F01LogP4_exact hBridge19
theorem q11EdgeS002G036082F01LogP6_exact : (q11EdgeS002G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F01LogP6 := by
  have hBridge1 : q11EdgeS002G036082F01LogP6 = N3.frac (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625) (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801) := rfl
  have hBridge2 : q11EdgeS002G036082F01LogP5 = N3.frac (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625) (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249) := rfl
  have hBridge3 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hInt4 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge8 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge10 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge9.trans hBridge8
  have hInt11 : (2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (503369210725643068803577723678114043492187548861265223376024757279176024531550182784315391780288101572265625 : Int) * (3470382379252257588025 : Int) * (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 : Int) = (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625 : Int) * 2015429765499974146542874156825746419339982530124773558114049739867372621960542090188305619394979764388717815515894287812249 * 4580084954415780663067449 := rfl
  have hBridge15 : (q11EdgeS002G036082F01LogP5 * (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625) (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625 : Int) * 9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 = (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625 : Int) * 9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 := rfl
  have hBridge19 : (q11EdgeS002G036082F01LogP5 * (q11EdgeS002G036082F01LogY ^ 2)) = q11EdgeS002G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01LogY ^ 2) 5 q11EdgeS002G036082F01LogP5 q11EdgeS002G036082F01LogP6 q11EdgeS002G036082F01LogP5_exact hBridge19
def q11EdgeS002G036082F01LogPositive : QI := ⟨((186746669007 : Rat) / 68719476736), ((2987946704115 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F01LogPositive_exact : logPos q11EdgeS002G036082F01LogArgument q11EdgeS002G036082F01LogK = q11EdgeS002G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082F01LogArgument q11EdgeS002G036082F01LogK q11EdgeS002G036082F01LogDown q11EdgeS002G036082F01LogUp q11EdgeS002G036082F01LogY q11EdgeS002G036082F01LogH0 q11EdgeS002G036082F01LogP6 q11EdgeS002G036082F01LogPositive
    q11EdgeS002G036082F01LogDown_exact q11EdgeS002G036082F01LogUp_exact q11EdgeS002G036082F01LogY_exact q11EdgeS002G036082F01LogH0_exact q11EdgeS002G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01LogDown = N3.frac (1040601676331) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F01LogUp = N3.frac (260150419083) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G036082F01LogY = N3.frac (-58909951445) (2140113304107) := rfl
  have hBridge7 : q11EdgeS002G036082F01LogH0 = N3.frac (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148) (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173) := rfl
  have hBridge8 : q11EdgeS002G036082F01LogP6 = N3.frac (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625) (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1040601676331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040601676330 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2140113304107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140113304106 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58909951445 : Int) * 1 < (0 : Int) * 2140113304107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58909951444 rfl
  have hBridge16 : q11EdgeS002G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082F01LogY) = N3.frac (58909951445) (2140113304107) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58909951445) (2140113304107))
  have hInt18 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58909951445 : Int) * (155227305699170046766448076361860040166057930229843293235105740546720688246103907203761474920040558612055167137285335878585148 : Int) * (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) = (-9144433041676279231809835433590827216068222406897266094438976145048083498554963383798374208901174565266846487718838785717967483978138860 : Int) * 2140113304107 * 155188091943498009283801310075582474289178654819607563974781829969787691890961740944499532693413441857931271794723860161543173 := rfl
  have hBridge22 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0) = N3.frac (-9144433041676279231809835433590827216068222406897266094438976145048083498554963383798374208901174565266846487718838785717967483978138860) (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9144433041676279231809835433590827216068222406897266094438976145048083498554963383798374208901174565266846487718838785717967483978138860 : Int) * (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) = (-18288866083352558463619670867181654432136444813794532188877952290096166997109926767596748417802349130533692975437677571435934967956277720 : Int) * 1 * 332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) = N3.frac (-18288866083352558463619670867181654432136444813794532188877952290096166997109926767596748417802349130533692975437677571435934967956277720) (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19755042519718635074623673532654052946641756634699590030748034093721116858021704909923716924449034867953246501115109048293788641789801495890580884545844570463707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58909951445 : Int) * (1746883639160388212403119424962907683553388273823555525856334809328053312057494489396654372836212546771131207349647811797119140625 : Int) * (19755042519718635074623673532654052946641756634699590030748034093721116858021704909923716924449034867953246501115109048293788641789801495890580884545844570463707 : Int) = (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 2140113304107 * 9230839545648156600235461540978700706099173737554120845196962133966081783531277070686286560221113510731012845227792048646792063764767262559735382801 := rfl
  have hBridge32 : ((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) = N3.frac (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125) (19755042519718635074623673532654052946641756634699590030748034093721116858021704909923716924449034867953246501115109048293788641789801495890580884545844570463707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2140113304107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58909951445 : Int) * (-58909951445 : Int) * (4580084954415780663067449 : Int) = (3470382379252257588025 : Int) * 2140113304107 * 2140113304107 := rfl
  have hBridge37 : (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) = N3.frac (3470382379252257588025) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082F01LogY ^ 2) = (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogY) := pow_two q11EdgeS002G036082F01LogY
  have hBridge39 : (q11EdgeS002G036082F01LogY ^ 2) = N3.frac (3470382379252257588025) (4580084954415780663067449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4580084954415780663067449 - (3470382379252257588025 : Int) * 1) * (4580084954415780663067449 : Int) = (4576614572036528405479424 : Int) * 1 * 4580084954415780663067449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2)) = N3.frac (4576614572036528405479424) (4580084954415780663067449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19755042519718635074623673532654052946641756634699590030748034093721116858021704909923716924449034867953246501115109048293788641789801495890580884545844570463707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4580084954415780663067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19740073899672469221820965598269791111296871852505187270370311655292250109213660195793530323812583136198382016101829849911130618184566341754824798051520198213632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4576614572036528405479424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 4580084954415780663067449 * (19740073899672469221820965598269791111296871852505187270370311655292250109213660195793530323812583136198382016101829849911130618184566341754824798051520198213632 : Int) = (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 19755042519718635074623673532654052946641756634699590030748034093721116858021704909923716924449034867953246501115109048293788641789801495890580884545844570463707 * (4576614572036528405479424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))) = N3.frac (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125) (19740073899672469221820965598269791111296871852505187270370311655292250109213660195793530323812583136198382016101829849911130618184566341754824798051520198213632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19740073899672469221820965598269791111296871852505187270370311655292250109213660195793530323812583136198382016101829849911130618184566341754824798051520198213632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * (9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 : Int) = (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 1 * 19740073899672469221820965598269791111296871852505187270370311655292250109213660195793530323812583136198382016101829849911130618184566341754824798051520198213632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2)))) = N3.frac (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125) (9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G036082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G036082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260150419083 : Int) * 1099511627776 - (1040601676331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040601676331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1040601676331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1040601676331 : Int) = (1 : Int) * 1099511627776 * (1040601676331 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) / q11EdgeS002G036082F01LogDown) = N3.frac (1) (1040601676331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18288866083352558463619670867181654432136444813794532188877952290096166997109926767596748417802349130533692975437677571435934967956277720 : Int) * 9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 - (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511) * (108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976 : Int) = (-5978649358792567772141661769927174953006595532615020852165116522278271747013089839879344649846585601902183622427947380460765490368048567632021401625095295743895 : Int) * 332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 * 9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) = N3.frac (-5978649358792567772141661769927174953006595532615020852165116522278271747013089839879344649846585601902183622427947380460765490368048567632021401625095295743895) (108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5978649358792567772141661769927174953006595532615020852165116522278271747013089839879344649846585601902183622427947380460765490368048567632021401625095295743895 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976) * (51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000 : Int) = (140687196315990467443869730095472111399112626567059723008713414587090247642553087469865741875731879302300564283876167085878902803284907466950652426254559320978628462782755613309 : Int) * 108570406448198580720015310790483851112132795188778529987036714104107375600675131076864416780969207249091101088560064174511218400015114879651536389283361090174976 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogK : Rat) * L2.lo)) = N3.frac (140687196315990467443869730095472111399112626567059723008713414587090247642553087469865741875731879302300564283876167085878902803284907466950652426254559320978628462782755613309) (51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18288866083352558463619670867181654432136444813794532188877952290096166997109926767596748417802349130533692975437677571435934967956277720 : Int) * 9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 + (102908830363003370160018112091101212564147528276178020525458125663178953689678433418711976449228208067987130952691979730818786765098876953125 : Int) * 332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511) * (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) = (-1992883119597522589959222500647033603162065688870264725251290300067451765151003691763135889557886688896840046848308934321682869802941671184669364264306667591715 : Int) * 332120100207260431803732982378750038953596507161207983787159724161110213278067422182657881820018510090784430964327136219989586744958711511 * 9870036949836234610910482799134895555648435926252593635185155827646125054606830097896765161906291568099191008050914924955565309092283170877412399025760099106816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) = N3.frac (-1992883119597522589959222500647033603162065688870264725251290300067451765151003691763135889557886688896840046848308934321682869802941671184669364264306667591715) (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040601676331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1992883119597522589959222500647033603162065688870264725251290300067451765151003691763135889557886688896840046848308934321682869802941671184669364264306667591715 : Int) * 1040601676331 + (1 : Int) * 36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992) * (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) = (-1992883119562744503102459343280740356380302014595779743982878125677327288442423744460592419054693319521788162134750013252510943428293172313077068430461791541283 : Int) * 36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 * 1040601676331 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) / q11EdgeS002G036082F01LogDown)) = N3.frac (-1992883119562744503102459343280740356380302014595779743982878125677327288442423744460592419054693319521788162134750013252510943428293172313077068430461791541283) (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1992883119562744503102459343280740356380302014595779743982878125677327288442423744460592419054693319521788162134750013252510943428293172313077068430461791541283 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992) * (17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000 : Int) = (46895732105346739299156643164166971456466928126391100764566162133875988487515363368434568596086512932812771764152375177730673128152205081227831793937424337029079561796015889537 : Int) * 36190135482732860240005103596827950370710931729592843329012238034702458533558377025621472260323069083030367029520021391503739466671704959883845463094453696724992 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) / q11EdgeS002G036082F01LogDown)) + ((q11EdgeS002G036082F01LogK : Rat) * L2.hi)) = N3.frac (46895732105346739299156643164166971456466928126391100764566162133875988487515363368434568596086512932812771764152375177730673128152205081227831793937424337029079561796015889537) (17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987946704112 : Int) * 51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000 ≤ (140687196315990467443869730095472111399112626567059723008713414587090247642553087469865741875731879302300564283876167085878902803284907466950652426254559320978628462782755613309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50542698195946256239680822911129209883794273118376897340732292843926768298460124876091257856072543160678096849115207597837322092072112187722303185071970966192259052179799670784 rfl
  have hInt115 : (140687196315990467443869730095472111399112626567059723008713414587090247642553087469865741875731879302300564283876167085878902803284907466950652426254559320978628462782755613309 : Int) * 1099511627776 < ((2987946704112 : Int)+1) * 51770404075717249259956031222574163013521573633565201753157002498677909660661283052856644049152949928803968948631317221885308456428105773759620852128677888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227705879770993020275208311444953129727300515188304412424709654751141362201158176765386193080406768125872099516109624047986364355993586037317667056706921807740947820200329215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogK : Rat) * L2.lo))) = N3.frac (2987946704112) 1099511627776 := root129_rdn_cert (2987946704112 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987946704115 : Int)-1) * 17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000 < (46895732105346739299156643164166971456466928126391100764566162133875988487515363368434568596086512932812771764152375177730673128152205081227831793937424337029079561796015889537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567697421687118755027204094765681210041152159605666832347463018413144532463720966936846993216413290568508411771639624609052044180679261879888935030757093350212776387476979711 rfl
  have hInt119 : (46895732105346739299156643164166971456466928126391100764566162133875988487515363368434568596086512932812771764152375177730673128152205081227831793937424337029079561796015889537 : Int) * 1099511627776 ≤ (2987946704115 : Int) * 17256801358572416419985343740858054337840524544521733917719000832892636553553761017618881349717649976267989649543772407295102818809368591253206950709559296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16689103936885297664958139646092373127799372384916067085371537814479492021090040050682034356501236685699481237772132782686050774628689329373318015678802202649787223612523020288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) / q11EdgeS002G036082F01LogDown)) + ((q11EdgeS002G036082F01LogK : Rat) * L2.hi))) = N3.frac (2987946704115) 1099511627776 := root129_rup_cert (2987946704115 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082F01LogPositive.lo = N3.frac (186746669007) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G036082F01LogPositive.hi = N3.frac (2987946704115) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987946704112 : Int) * 68719476736 = (186746669007 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogK : Rat) * L2.lo))) = q11EdgeS002G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987946704115 : Int) * 1099511627776 = (2987946704115 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082F01LogY * q11EdgeS002G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082F01LogY) * q11EdgeS002G036082F01LogP6) / ((1 : Rat) - (q11EdgeS002G036082F01LogY ^ 2))))) + ((q11EdgeS002G036082F01LogUp - q11EdgeS002G036082F01LogDown) / q11EdgeS002G036082F01LogDown)) + ((q11EdgeS002G036082F01LogK : Rat) * L2.hi))) = q11EdgeS002G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082F01LogValue : QI := ⟨((186746669007 : Rat) / 68719476736), ((2987946704115 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082F01LogValue_exact : logI q11EdgeS002G036082F01LogArgument = q11EdgeS002G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082F01LogArgument q11EdgeS002G036082F01LogK q11EdgeS002G036082F01LogPositive q11EdgeS002G036082F01LogValue q11EdgeS002G036082F01LogK_exact q11EdgeS002G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01LogArgument = N3.frac (384670539675260553160102413129809194341085801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (384670539675260553160102413129809194341085801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384670539675260553160102413129809194341085800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F01LogPositive.lo = N3.frac (186746669007) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G036082F01LogPositive.hi = N3.frac (2987946704115) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082F01LogValue.lo = N3.frac (186746669007) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G036082F01LogValue.hi = N3.frac (2987946704115) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186746669007 : Int) * 68719476736 = (186746669007 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G036082F01LogPositive.lo = q11EdgeS002G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2987946704115 : Int) * 1099511627776 = (2987946704115 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082F01LogPositive.hi = q11EdgeS002G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082F01AtanMagnitude : Rat := ((19586173526968127818349 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082F01AtanReduced : Rat := ((1025839288950000000000 : Rat) / 19586173526968127818349)
def q11EdgeS002G036082F01AtanRatio : Rat := ((1025839288950000000000 : Rat) / 19586173526968127818349)
def q11EdgeS002G036082F01AtanDown : Rat := ((57587676575 : Rat) / 1099511627776)
def q11EdgeS002G036082F01AtanUp : Rat := ((1799614893 : Rat) / 34359738368)
def q11EdgeS002G036082F01AtanIndex : Nat := 0
theorem q11EdgeS002G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082F01AtanArgument = q11EdgeS002G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082F01AtanArgument = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (19586173526968127818349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19586173526968127818349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082F01AtanMagnitude = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19586173526968127818349 : Int) * 1025839288950000000000 = (19586173526968127818349 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082F01AtanArgument = q11EdgeS002G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082F01AtanMagnitude = q11EdgeS002G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G036082F01AtanMagnitude = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (19586173526968127818349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18560334238018127818348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (19586173526968127818349 : Int) = (1025839288950000000000 : Int) * 1 * (19586173526968127818349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082F01AtanMagnitude) = N3.frac (1025839288950000000000) (19586173526968127818349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082F01AtanReduced = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hInt14 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 19586173526968127818349 = (1025839288950000000000 : Int) * 19586173526968127818349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082F01AtanMagnitude) = q11EdgeS002G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082F01AtanIndex_exact : atIdx q11EdgeS002G036082F01AtanReduced = q11EdgeS002G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G036082F01AtanReduced = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19586173526968127818349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19586173526968127818348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1025839288950000000000 : Int) * 8 < (1 : Int) * 19586173526968127818349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11379459215368127818348 rfl
  have hBridge13 : q11EdgeS002G036082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082F01AtanIndex]
theorem q11EdgeS002G036082F01AtanRatio_exact : (q11EdgeS002G036082F01AtanReduced - (q11EdgeS002G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082F01AtanReduced * ((q11EdgeS002G036082F01AtanIndex : Rat) / 4)) = q11EdgeS002G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G036082F01AtanReduced = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 1 - (0 : Int) * 19586173526968127818349) * (19586173526968127818349 : Int) = (1025839288950000000000 : Int) * 19586173526968127818349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082F01AtanReduced - ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1025839288950000000000) (19586173526968127818349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19586173526968127818349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082F01AtanReduced * ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082F01AtanReduced * ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1025839288950000000000 : Int) * 1 * (19586173526968127818349 : Int) = (1025839288950000000000 : Int) * 19586173526968127818349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F01AtanReduced - ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F01AtanReduced * ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1025839288950000000000) (19586173526968127818349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082F01AtanRatio = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hInt35 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19586173526968127818349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1025839288950000000000 : Int) * 19586173526968127818349 = (1025839288950000000000 : Int) * 19586173526968127818349 := rfl
  have hBridge38 : ((q11EdgeS002G036082F01AtanReduced - ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F01AtanReduced * ((q11EdgeS002G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082F01AtanDown_exact : rdn q11EdgeS002G036082F01AtanRatio = q11EdgeS002G036082F01AtanDown := by
  have hBridge1 : q11EdgeS002G036082F01AtanRatio = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hInt2 : 0 < (19586173526968127818349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57587676575 : Int) * 19586173526968127818349 ≤ (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17121324738857437525325 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 < ((57587676575 : Int)+1) * 19586173526968127818349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2464848788110690293023 rfl
  have hBridge5 : (rdn q11EdgeS002G036082F01AtanRatio) = N3.frac (57587676575) 1099511627776 := root129_rdn_cert (57587676575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57587676575 : Int) * 1099511627776 = (57587676575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082F01AtanRatio) = q11EdgeS002G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082F01AtanUp_exact : rup q11EdgeS002G036082F01AtanRatio = q11EdgeS002G036082F01AtanUp := by
  have hBridge1 : q11EdgeS002G036082F01AtanRatio = N3.frac (1025839288950000000000) (19586173526968127818349) := rfl
  have hInt2 : 0 < (19586173526968127818349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57587676576 : Int)-1) * 19586173526968127818349 < (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17121324738857437525324 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 ≤ (57587676576 : Int) * 19586173526968127818349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2464848788110690293024 rfl
  have hBridge5 : (rup q11EdgeS002G036082F01AtanRatio) = N3.frac (57587676576) 1099511627776 := root129_rup_cert (57587676576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F01AtanUp = N3.frac (1799614893) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57587676576 : Int) * 34359738368 = (1799614893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082F01AtanRatio) = q11EdgeS002G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082F01AtanH0 : Rat := ((162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS002G036082F01AtanH1 : Rat := ((44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS002G036082F01AtanH2 : Rat := ((111093721725479560238052248632509541857810103231532161106548299236148105263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G036082F01AtanH3 : Rat := ((13125513257635077432107464948965845667772421834909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G036082F01AtanH4 : Rat := ((1206212450120105426199301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F01AtanP1 : Rat := ((3316340493306803730625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082F01AtanP2 : Rat := ((10998114267546414319644431925375417562890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082F01AtanP3 : Rat := ((36473491695479472052315154234713284428811583529540114308837890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082F01AtanP4 : Rat := ((120958517442008001538447618859875805883726532866471858812324516412932986377105712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082F01AtanP5 : Rat := ((401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082F01AtanP6 : Rat := ((1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082F01AtanH6_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 6 0 = q11EdgeS002G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082F01AtanH5_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 5 1 = q11EdgeS002G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3316340493306803730625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH6)) = q11EdgeS002G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 5 0 q11EdgeS002G036082F01AtanH6 q11EdgeS002G036082F01AtanH5 q11EdgeS002G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a7e24e1c6d4bca0 : q11EdgeS002G036082F01AtanH4 = N3.frac (1206212450120105426199301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanH4_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 4 2 = q11EdgeS002G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH4 = N3.frac (1206212450120105426199301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a7e24e1c6d4bca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3316340493306803730625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-301485499391527611875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH5) = N3.frac (-301485499391527611875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-301485499391527611875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206212450120105426199301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH5)) = N3.frac (1206212450120105426199301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206212450120105426199301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206212450120105426199301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH5)) = q11EdgeS002G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 4 1 q11EdgeS002G036082F01AtanH5 q11EdgeS002G036082F01AtanH4 q11EdgeS002G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ce58cc3db087538 : q11EdgeS002G036082F01AtanH3 = N3.frac (13125513257635077432107464948965845667772421834909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanH3_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 3 3 = q11EdgeS002G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH3 = N3.frac (13125513257635077432107464948965845667772421834909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ce58cc3db087538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH4 = N3.frac (1206212450120105426199301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a7e24e1c6d4bca0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3316340493306803730625 : Int) * (1206212450120105426199301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4000211191864118817956935068671644161567293125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH4) = N3.frac (-4000211191864118817956935068671644161567293125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4000211191864118817956935068671644161567293125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13125513257635077432107464948965845667772421834909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH4)) = N3.frac (13125513257635077432107464948965845667772421834909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13125513257635077432107464948965845667772421834909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13125513257635077432107464948965845667772421834909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH4)) = q11EdgeS002G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 3 2 q11EdgeS002G036082F01AtanH4 q11EdgeS002G036082F01AtanH3 q11EdgeS002G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5c3808d027d70bd : q11EdgeS002G036082F01AtanH2 = N3.frac (111093721725479560238052248632509541857810103231532161106548299236148105263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanH2_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 2 4 = q11EdgeS002G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH2 = N3.frac (111093721725479560238052248632509541857810103231532161106548299236148105263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5c3808d027d70bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH3 = N3.frac (13125513257635077432107464948965845667772421834909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ce58cc3db087538
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3316340493306803730625 : Int) * (13125513257635077432107464948965845667772421834909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-43528671111730505139098782858864927864276454326366651022578289057388125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH3) = N3.frac (-43528671111730505139098782858864927864276454326366651022578289057388125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-43528671111730505139098782858864927864276454326366651022578289057388125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111093721725479560238052248632509541857810103231532161106548299236148105263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH3)) = N3.frac (111093721725479560238052248632509541857810103231532161106548299236148105263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111093721725479560238052248632509541857810103231532161106548299236148105263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111093721725479560238052248632509541857810103231532161106548299236148105263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH3)) = q11EdgeS002G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 2 3 q11EdgeS002G036082F01AtanH3 q11EdgeS002G036082F01AtanH2 q11EdgeS002G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6202569de5279db0 : q11EdgeS002G036082F01AtanH1 = N3.frac (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanH1_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 1 5 = q11EdgeS002G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH1 = N3.frac (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6202569de5279db0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH2 = N3.frac (111093721725479560238052248632509541857810103231532161106548299236148105263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5c3808d027d70bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3316340493306803730625 : Int) * (111093721725479560238052248632509541857810103231532161106548299236148105263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-73684921582073132747135626557582822567211615149825198654739249475855295430262478241742719355875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH2) = N3.frac (-73684921582073132747135626557582822567211615149825198654739249475855295430262478241742719355875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-73684921582073132747135626557582822567211615149825198654739249475855295430262478241742719355875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH2)) = N3.frac (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH2)) = q11EdgeS002G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 1 4 q11EdgeS002G036082F01AtanH2 q11EdgeS002G036082F01AtanH1 q11EdgeS002G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc83ca06fcee84c5 : q11EdgeS002G036082F01AtanH0 = N3.frac (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanH0_exact : hsum (-q11EdgeS002G036082F01AtanDown ^ 2) 0 6 = q11EdgeS002G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge8 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (-3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F01AtanH0 = N3.frac (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc83ca06fcee84c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F01AtanH1 = N3.frac (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6202569de5279db0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3316340493306803730625 : Int) * (44782042832757038597548320203003011584089583354339882970233134514790758945963189072240461106312221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-148512502019271891737911827209303810134247741099604896246378635021209932809824976893582742591140402497551757138829468125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH1) = N3.frac (-148512502019271891737911827209303810134247741099604896246378635021209932809824976893582742591140402497551757138829468125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-148512502019271891737911827209303810134247741099604896246378635021209932809824976893582742591140402497551757138829468125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH1)) = N3.frac (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F01AtanDown ^ 2)) * q11EdgeS002G036082F01AtanH1)) = q11EdgeS002G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F01AtanDown ^ 2) 0 5 q11EdgeS002G036082F01AtanH1 q11EdgeS002G036082F01AtanH0 q11EdgeS002G036082F01AtanH1_exact hBridge33
theorem q11EdgeS002G036082F01AtanP0_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1bcb1641f5bcb924 : q11EdgeS002G036082F01AtanP1 = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP1_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP1 = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bcb1641f5bcb924
  have hBridge2 : q11EdgeS002G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP0 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3316340493306803730625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3316340493306803730625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP0 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 0 q11EdgeS002G036082F01AtanP0 q11EdgeS002G036082F01AtanP1 q11EdgeS002G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6e56a516864a504 : q11EdgeS002G036082F01AtanP2 = N3.frac (10998114267546414319644431925375417562890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP2_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP2 = N3.frac (10998114267546414319644431925375417562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6e56a516864a504
  have hBridge2 : q11EdgeS002G036082F01AtanP1 = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bcb1641f5bcb924
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3316340493306803730625 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10998114267546414319644431925375417562890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP1 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (10998114267546414319644431925375417562890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10998114267546414319644431925375417562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10998114267546414319644431925375417562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP1 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 1 q11EdgeS002G036082F01AtanP1 q11EdgeS002G036082F01AtanP2 q11EdgeS002G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85c6a00b632b5e66 : q11EdgeS002G036082F01AtanP3 = N3.frac (36473491695479472052315154234713284428811583529540114308837890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP3_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP3 = N3.frac (36473491695479472052315154234713284428811583529540114308837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85c6a00b632b5e66
  have hBridge2 : q11EdgeS002G036082F01AtanP2 = N3.frac (10998114267546414319644431925375417562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6e56a516864a504
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10998114267546414319644431925375417562890625 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36473491695479472052315154234713284428811583529540114308837890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP2 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (36473491695479472052315154234713284428811583529540114308837890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36473491695479472052315154234713284428811583529540114308837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36473491695479472052315154234713284428811583529540114308837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP2 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 2 q11EdgeS002G036082F01AtanP2 q11EdgeS002G036082F01AtanP3 q11EdgeS002G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f709c4ff45e7d163 : q11EdgeS002G036082F01AtanP4 = N3.frac (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP4_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP4 = N3.frac (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f709c4ff45e7d163
  have hBridge2 : q11EdgeS002G036082F01AtanP3 = N3.frac (36473491695479472052315154234713284428811583529540114308837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85c6a00b632b5e66
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36473491695479472052315154234713284428811583529540114308837890625 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP3 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP3 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 3 q11EdgeS002G036082F01AtanP3 q11EdgeS002G036082F01AtanP4 q11EdgeS002G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d849653a098dd53 : q11EdgeS002G036082F01AtanP5 = N3.frac (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP5_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP5 = N3.frac (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d849653a098dd53
  have hBridge2 : q11EdgeS002G036082F01AtanP4 = N3.frac (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f709c4ff45e7d163
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120958517442008001538447618859875805883726532866471858812324516412932986377105712890625 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP4 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP4 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 4 q11EdgeS002G036082F01AtanP4 q11EdgeS002G036082F01AtanP5 q11EdgeS002G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec101193646b8302 : q11EdgeS002G036082F01AtanP6 = N3.frac (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanP6_exact : (q11EdgeS002G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G036082F01AtanP6 = N3.frac (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec101193646b8302
  have hBridge2 : q11EdgeS002G036082F01AtanP5 = N3.frac (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d849653a098dd53
  have hBridge3 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57587676575 : Int) * (57587676575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3316340493306803730625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F01AtanDown ^ 2) = (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanDown) := pow_two q11EdgeS002G036082F01AtanDown
  have hBridge10 : (q11EdgeS002G036082F01AtanDown ^ 2) = N3.frac (3316340493306803730625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401139629403288439134037321747533096840567957052881612685020922502052214981449927019430103382968902587890625 : Int) * (3316340493306803730625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F01AtanP5 * (q11EdgeS002G036082F01AtanDown ^ 2)) = N3.frac (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F01AtanP5 * (q11EdgeS002G036082F01AtanDown ^ 2)) = q11EdgeS002G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F01AtanDown ^ 2) 5 q11EdgeS002G036082F01AtanP5 q11EdgeS002G036082F01AtanP6 q11EdgeS002G036082F01AtanP5_exact hBridge19
def q11EdgeS002G036082F01AtanSeries : QI := ⟨((11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Rat) / (63 * 2 ^ 520)), ((11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Rat) / (63 * 2 ^ 520))⟩
def q11EdgeS002G036082F01AtanShifted : QI := ⟨((11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Rat) / (63 * 2 ^ 520)), ((11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Rat) / (63 * 2 ^ 520))⟩
def q11EdgeS002G036082F01AtanPositive : QI := ⟨((31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Rat) / (6008148193359375 * 2 ^ 520)), ((31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Rat) / (6008148193359375 * 2 ^ 520))⟩
def q11EdgeS002G036082F01AtanValue : QI := ⟨((208696715189 : Rat) / 137438953472), ((834786860757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dd5e332d47aa9981 : q11EdgeS002G036082F01AtanSeries.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd580515419b6052 : q11EdgeS002G036082F01AtanSeries.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanSeries_exact : atser q11EdgeS002G036082F01AtanRatio = q11EdgeS002G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082F01AtanRatio q11EdgeS002G036082F01AtanDown q11EdgeS002G036082F01AtanUp q11EdgeS002G036082F01AtanH0 q11EdgeS002G036082F01AtanP6 q11EdgeS002G036082F01AtanSeries
    q11EdgeS002G036082F01AtanDown_exact q11EdgeS002G036082F01AtanUp_exact q11EdgeS002G036082F01AtanH0_exact q11EdgeS002G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01AtanDown = N3.frac (57587676575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F01AtanUp = N3.frac (1799614893) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G036082F01AtanH0 = N3.frac (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc83ca06fcee84c5
  have hBridge7 : q11EdgeS002G036082F01AtanP6 = N3.frac (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec101193646b8302
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57587676575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57587676575 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (57587676575 : Int) * (162533229817455969256584996008980444272637217207141476412085160827039590254251170284774074514057542977964348077144262614563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (9359911071417800646851359939162831620272443186832888123887151663064415438282338413174820050060496075954173228947306945064317928961725 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) = N3.frac (9359911071417800646851359939162831620272443186832888123887151663064415438282338413174820050060496075954173228947306945064317928961725) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57587676575 : Int) * (1330315596460210012861432660453869426640192479594101884550136199024001378223132265601284202413311200791318463544905185699462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (76609784311628789077240774341359225248636093410612426605071232801594022031467989094893752553234599905995331746449927823100984096527099609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) = N3.frac (76609784311628789077240774341359225248636093410612426605071232801594022031467989094893752553234599905995331746449927823100984096527099609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76609784311628789077240774341359225248636093410612426605071232801594022031467989094893752553234599905995331746449927823100984096527099609375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5893060331663753005941598026258401942202776416200955892697787138584155540882153007299519427171892300461179365111532909469306468963623046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat)) = N3.frac (5893060331663753005941598026258401942202776416200955892697787138584155540882153007299519427171892300461179365111532909469306468963623046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : ((9359911071417800646851359939162831620272443186832888123887151663064415438282338413174820050060496075954173228947306945064317928961725 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (5893060331663753005941598026258401942202776416200955892697787138584155540882153007299519427171892300461179365111532909469306468963623046875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) - ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat))) = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt37 : ((9359911071417800646851359939162831620272443186832888123887151663064415438282338413174820050060496075954173228947306945064317928961725 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (5893060331663753005941598026258401942202776416200955892697787138584155540882153007299519427171892300461179365111532909469306468963623046875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (11315438163533806926585033361773109614992883443719626843243101052031653023098450832624827068995224654268372065967688115954378953267449046632958036875877066725 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) + ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat))) = N3.frac (11315438163533806926585033361773109614992883443719626843243101052031653023098450832624827068995224654268372065967688115954378953267449046632958036875877066725) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1799614893 : Int) * 1099511627776 - (57587676575 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G036082F01AtanUp - q11EdgeS002G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt47 : ((11315438163533806926585033361773109614992883443719626843243101052031653023098450832624827068995224654268372065967688115954378953267449046632958036875877066725 : Int) * 1099511627776 + (1 : Int) * ((63 * 2 ^ 520 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * ((63 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) + ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F01AtanUp - q11EdgeS002G036082F01AtanDown)) = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082F01AtanSeries.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd5e332d47aa9981
  have hBridge52 : q11EdgeS002G036082F01AtanSeries.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd580515419b6052
  have hInt53 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt54 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt55 : (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) - ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat))) = q11EdgeS002G036082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt58 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt59 : (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanH0) + ((q11EdgeS002G036082F01AtanDown * q11EdgeS002G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F01AtanUp - q11EdgeS002G036082F01AtanDown)) = q11EdgeS002G036082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cfed293bbe2bb09e : q11EdgeS002G036082F01AtanShifted.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d2baf39747c2b20 : q11EdgeS002G036082F01AtanShifted.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanShifted_exact : atanS q11EdgeS002G036082F01AtanReduced = q11EdgeS002G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082F01AtanReduced q11EdgeS002G036082F01AtanRatio q11EdgeS002G036082F01AtanIndex q11EdgeS002G036082F01AtanSeries q11EdgeS002G036082F01AtanShifted
    q11EdgeS002G036082F01AtanIndex_exact q11EdgeS002G036082F01AtanRatio_exact q11EdgeS002G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01AtanSeries.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd5e332d47aa9981
  have hBridge5 : q11EdgeS002G036082F01AtanSeries.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd580515419b6052
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt8 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt9 : ((0 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * 1) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * 1 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082F01AtanSeries.lo) = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt13 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : ((0 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * 1) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * 1 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082F01AtanSeries.hi) = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082F01AtanShifted.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfed293bbe2bb09e
  have hBridge17 : q11EdgeS002G036082F01AtanShifted.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d2baf39747c2b20
  have hInt18 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt19 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt20 : (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082F01AtanSeries.lo) = q11EdgeS002G036082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt24 : (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082F01AtanSeries.hi) = q11EdgeS002G036082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a5accd1c2ac99b7 : q11EdgeS002G036082F01AtanPositive.lo = N3.frac (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4dfcb7c74c5bbc6 : q11EdgeS002G036082F01AtanPositive.hi = N3.frac (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F01AtanPositive_exact : atanP q11EdgeS002G036082F01AtanMagnitude = q11EdgeS002G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082F01AtanMagnitude q11EdgeS002G036082F01AtanReduced q11EdgeS002G036082F01AtanShifted q11EdgeS002G036082F01AtanPositive
    q11EdgeS002G036082F01AtanReduced_exact q11EdgeS002G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01AtanMagnitude = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (19586173526968127818349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18560334238018127818348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082F01AtanShifted.lo = N3.frac (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfed293bbe2bb09e
  have hBridge24 : q11EdgeS002G036082F01AtanShifted.hi = N3.frac (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d2baf39747c2b20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((63 * 2 ^ 520 : Nat) : Int) - (11315438163730477085254940872350150240469852920981788526230994234535779911554849252170472303062803938761372060150757212615027570509862269100753198850173347813 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Int) * 100000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F01AtanShifted.hi) = N3.frac (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt42 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((63 * 2 ^ 520 : Nat) : Int) - (11315438163533806184059431572140230866351532135160982125693272610711210543177271371021228917843945734528924242309258257845778949214302453500342947459373160475 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Int) * 200000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F01AtanShifted.lo) = N3.frac (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082F01AtanPositive.lo = N3.frac (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a5accd1c2ac99b7
  have hBridge46 : q11EdgeS002G036082F01AtanPositive.hi = N3.frac (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4dfcb7c74c5bbc6
  have hInt47 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F01AtanShifted.hi) = q11EdgeS002G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F01AtanShifted.lo) = q11EdgeS002G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082F01AtanValue_exact : atanI q11EdgeS002G036082F01AtanArgument = q11EdgeS002G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082F01AtanArgument q11EdgeS002G036082F01AtanMagnitude q11EdgeS002G036082F01AtanPositive q11EdgeS002G036082F01AtanValue
    q11EdgeS002G036082F01AtanMagnitude_exact q11EdgeS002G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01AtanArgument = N3.frac (19586173526968127818349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (19586173526968127818349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19586173526968127818349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F01AtanPositive.lo = N3.frac (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a5accd1c2ac99b7
  have hBridge10 : q11EdgeS002G036082F01AtanPositive.hi = N3.frac (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4dfcb7c74c5bbc6
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1669573721512 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) ≤ (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19130114546514403435191599454317398708628506443385968484476688673221416878549397532901967947039839625845918349884630667128460466962526988967551051714289935665124117131034624 rfl
  have hInt13 : (31314404365640206660087435101541842360836165712865130474835139925768335971152306934910931381207401566206732712854699709195125071036664108373595806053082591905886434265689899 : Int) * 1099511627776 < ((1669573721512 : Int)+1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1492246283231290345891495635696475950336338446685339689268046945784226038800052162862633634613356564204667760118997780229608249276550987268418672098778864334875882868965375 rfl
  have hBridge14 : (rdn q11EdgeS002G036082F01AtanPositive.lo) = N3.frac (1669573721512) 1099511627776 := root129_rdn_cert (1669573721512 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1669573721514 : Int)-1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) < (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19130192519339573274288694974678328074634193621855226634287417209943524821413158059983806733550789029710142639670973400096411228129875293566007403877304518222926246280429567 rfl
  have hInt17 : (31314404365658962658916009752466571746615352930737380634314057780420468002627107605150472095147448738032308633078477293955616708298981579948499004724495589985041441576161493 : Int) * 1099511627776 ≤ (1669573721514 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1492168310406120506794400115335546584330651268216081539457318409062118095936291635780794848102407160340443470332655047261657488109202682669962319935764281777073753719570432 rfl
  have hBridge18 : (rup q11EdgeS002G036082F01AtanPositive.hi) = N3.frac (1669573721514) 1099511627776 := root129_rup_cert (1669573721514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082F01AtanValue.lo = N3.frac (208696715189) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G036082F01AtanValue.hi = N3.frac (834786860757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669573721512 : Int) * 137438953472 = (208696715189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082F01AtanPositive.lo) = q11EdgeS002G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669573721514 : Int) * 549755813888 = (834786860757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082F01AtanPositive.hi) = q11EdgeS002G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082F01 : EV := ⟨⟨((936354985183 : Rat) / 549755813888), ((1872709970373 : Rat) / 1099511627776)⟩, ⟨((186746669007 : Rat) / 137438953472), ((2987946704115 : Rat) / 2199023255552)⟩, ⟨((208696715189 : Rat) / 137438953472), ((834786860757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082F01AtU_exact : edge q11EdgeS002G036082F01U q11EdgeS002G036082Y = q11EdgeS002G036082F01 := by
  refine q11Edge082_exact q11EdgeS002G036082F01U q11EdgeS002G036082Y q11EdgeS002G036082F01LogArgument q11EdgeS002G036082F01AtanArgument q11EdgeS002G036082F01LogValue q11EdgeS002G036082F01AtanValue q11EdgeS002G036082F01
    q11EdgeS002G036082F01LogArgument_exact q11EdgeS002G036082F01AtanArgument_exact q11EdgeS002G036082F01LogValue_exact q11EdgeS002G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F01U = N3.frac (19586173526968127818349) (5040134484344442005000) := rfl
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
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (19586173526968127818349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19586173526968127818349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082F01LogValue.lo = N3.frac (186746669007) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G036082F01LogValue.hi = N3.frac (2987946704115) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186746669007 : Int) * (137438953472 : Int) = (186746669007 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) = N3.frac (186746669007) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2987946704115 : Int) * (2199023255552 : Int) = (2987946704115 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) = N3.frac (2987946704115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082F01AtanValue.lo = N3.frac (208696715189) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G036082F01AtanValue.hi = N3.frac (834786860757) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186746669007 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49307715535 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (49307715535) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138542161777287695429399478272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19586173526968127818349 : Int) * (49307715535 : Int) * (138542161777287695429399478272000 : Int) = (193149894537378419495734529070343 : Int) * 5040134484344442005000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (193149894537378419495734529070343) (138542161777287695429399478272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082360638885060120542183424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (208696715189 : Int) * (1082360638885060120542183424 : Int) = (334514515493256913846171875 : Int) * 1008026896868888401 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.lo) = N3.frac (334514515493256913846171875) (1082360638885060120542183424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138542161777287695429399478272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082360638885060120542183424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138542161777287695429399478272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((193149894537378419495734529070343 : Int) * 1082360638885060120542183424 + (334514515493256913846171875 : Int) * 138542161777287695429399478272000) * (138542161777287695429399478272000 : Int) = (235967752520515304468044529070343 : Int) * 138542161777287695429399478272000 * 1082360638885060120542183424 := rfl
  have hBridge57 : ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.lo)) = N3.frac (235967752520515304468044529070343) (138542161777287695429399478272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2987946704115 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788923448563 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (788923448563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19586173526968127818349 : Int) * (788923448563 : Int) * (11083372942183015634351958261760000 : Int) = (15451991563049032080239666709082487 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (15451991563049032080239666709082487) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (834786860757 : Int) * (4329442555540240482168733696 : Int) = (1338058061974630529273671875 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.hi) = N3.frac (1338058061974630529273671875) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15451991563049032080239666709082487 : Int) * 4329442555540240482168733696 + (1338058061974630529273671875 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (18877420201704086235180266709082487 : Int) * 11083372942183015634351958261760000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.hi)) = N3.frac (18877420201704086235180266709082487) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138542161777287695429399478272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1872709970366 : Int) * 138542161777287695429399478272000 ≤ (235967752520515304468044529070343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90091250532755333851203049095168 rfl
  have hInt80 : (235967752520515304468044529070343 : Int) * 1099511627776 < ((1872709970366 : Int)+1) * 138542161777287695429399478272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48450911244532361578196429176831 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.lo))) = N3.frac (1872709970366) 1099511627776 := root129_rdn_cert (1872709970366 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1872709970373 : Int)-1) * 11083372942183015634351958261760000 < (18877420201704086235180266709082487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9824427904862064296357704249638911 rfl
  have hInt84 : (18877420201704086235180266709082487 : Int) * 1099511627776 ≤ (1872709970373 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258945037320951337994254012121088 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.hi))) = N3.frac (1872709970373) 1099511627776 := root129_rup_cert (1872709970373 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082F01.g.lo = N3.frac (936354985183) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1872709970366 : Int) * 549755813888 = (936354985183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.lo))) = q11EdgeS002G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082F01.g.hi = N3.frac (1872709970373) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1872709970373 : Int) * 1099511627776 = (1872709970373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F01AtanValue.hi))) = q11EdgeS002G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082F01.l.lo = N3.frac (186746669007) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186746669007 : Int) * 137438953472 = (186746669007 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.lo) = q11EdgeS002G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082F01.l.hi = N3.frac (2987946704115) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2987946704115 : Int) * 2199023255552 = (2987946704115 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F01LogValue.hi) = q11EdgeS002G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082F01.a.lo = N3.frac (208696715189) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208696715189 : Int) * 137438953472 = (208696715189 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G036082F01AtanValue.lo = q11EdgeS002G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082F01.a.hi = N3.frac (834786860757) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834786860757 : Int) * 549755813888 = (834786860757 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082F01AtanValue.hi = q11EdgeS002G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082F01_exact : edge (q11EdgeS002G036082X + frequencyEdge 1) q11EdgeS002G036082Y = q11EdgeS002G036082F01 := by
  rw [q11EdgeS002G036082F01U_exact]
  exact q11EdgeS002G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
