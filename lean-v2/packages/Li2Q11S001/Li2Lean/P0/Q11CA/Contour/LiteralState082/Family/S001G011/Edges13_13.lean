/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082F04U : Rat := ((34565969213758423427029 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082F04LogArgument : Rat := ((1195010993369826019337682438211020412887766841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082F04AtanArgument : Rat := ((34565969213758423427029 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082F04U_exact : q11EdgeS001G011082X + frequencyEdge 4 = q11EdgeS001G011082F04U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 2 + (9 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (34565969213758423427029 : Int) * 5007809373708773605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G011082X + frequencyEdge 4) = N3.frac (34565969213758423427029) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082F04U = N3.frac (34565969213758423427029) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34565969213758423427029 : Int) * 5007809373708773605000 = (34565969213758423427029 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X + frequencyEdge 4) = q11EdgeS001G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082F04LogArgument_exact : q11EdgeS001G011082F04U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082F04LogArgument := by
  have hBridge1 : q11EdgeS001G011082F04U = N3.frac (34565969213758423427029) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34565969213758423427029 : Int) * (34565969213758423427029 : Int) * (25078154723405459334410359353144696025000000 : Int) = (1194806227686495121027779938211020412887766841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082F04U * q11EdgeS001G011082F04U) = N3.frac (1194806227686495121027779938211020412887766841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04U ^ 2) = (q11EdgeS001G011082F04U * q11EdgeS001G011082F04U) := pow_two q11EdgeS001G011082F04U
  have hBridge8 : (q11EdgeS001G011082F04U ^ 2) = N3.frac (1194806227686495121027779938211020412887766841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1194806227686495121027779938211020412887766841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082F04U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082F04LogArgument = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 = (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082F04U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082F04AtanArgument_exact : q11EdgeS001G011082F04U / q11EdgeS001G011082Y = q11EdgeS001G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G011082F04U = N3.frac (34565969213758423427029) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34565969213758423427029 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (34565969213758423427029 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082F04U / q11EdgeS001G011082Y) = N3.frac (34565969213758423427029) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082F04AtanArgument = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34565969213758423427029 : Int) * 452510423450000000000 = (34565969213758423427029 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082F04U / q11EdgeS001G011082Y) = q11EdgeS001G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082F04LogK : Int := 6
def q11EdgeS001G011082F04LogDown : Rat := ((12791344677 : Rat) / 17179869184)
def q11EdgeS001G011082F04LogUp : Rat := ((818646059329 : Rat) / 1099511627776)
def q11EdgeS001G011082F04LogY : Rat := ((-4388524507 : Rat) / 29971213861)
theorem q11EdgeS001G011082F04LogK_exact : logRed q11EdgeS001G011082F04LogArgument = q11EdgeS001G011082F04LogK := by
  have hBridge1 : q11EdgeS001G011082F04LogArgument = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9717841804909328439638551214353673254725239 : Int) * 1195010993369826019337682438211020412887766841 + (463069468897453048313487025788960336735078470 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082F04LogArgument.num = (1195010993369826019337682438211020412887766841 : Int) ∧ q11EdgeS001G011082F04LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (-9717841804909328439638551214353673254725239) (463069468897453048313487025788960336735078470) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1195010993369826019337682438211020412887766841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1195010993369826019337682438211020412887766841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1195010993369826019337682438211020412887766841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195010993369826019337682438211020412887766841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (1195010993369826019337682438211020412887766841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802500951148974698701131499300630272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802500951148974698701131499300630272799999999 rfl
  have hInt41 : (4 : Int) * 802500951148974698701131499300630272800000000 < (1195010993369826019337682438211020412887766841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375029175513579263208521317430540147463300522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1195010993369826019337682438211020412887766841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G011082F04LogDown_exact : rdn (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK) = q11EdgeS001G011082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogArgument = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605001902297949397402262998601260545600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195010993369826019337682438211020412887766841 : Int) * 1 * (1605001902297949397402262998601260545600000000 : Int) = (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK) = N3.frac (1195010993369826019337682438211020412887766841) (1605001902297949397402262998601260545600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605001902297949397402262998601260545600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818646059328 : Int) * 1605001902297949397402262998601260545600000000 ≤ (1195010993369826019337682438211020412887766841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112208165378827218380873927348878788667375616 rfl
  have hInt18 : (1195010993369826019337682438211020412887766841 : Int) * 1099511627776 < ((818646059328 : Int)+1) * 1605001902297949397402262998601260545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492793736919122179021389071252381756932624383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK)) = N3.frac (818646059328) 1099511627776 := root129_rdn_cert (818646059328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F04LogDown = N3.frac (12791344677) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818646059328 : Int) * 17179869184 = (12791344677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK)) = q11EdgeS001G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F04LogUp_exact : rup (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK) = q11EdgeS001G011082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogArgument = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605001902297949397402262998601260545600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195010993369826019337682438211020412887766841 : Int) * 1 * (1605001902297949397402262998601260545600000000 : Int) = (1195010993369826019337682438211020412887766841 : Int) * 25078154723405459334410359353144696025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK) = N3.frac (1195010993369826019337682438211020412887766841) (1605001902297949397402262998601260545600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605001902297949397402262998601260545600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818646059329 : Int)-1) * 1605001902297949397402262998601260545600000000 < (1195010993369826019337682438211020412887766841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112208165378827218380873927348878788667375615 rfl
  have hInt18 : (1195010993369826019337682438211020412887766841 : Int) * 1099511627776 ≤ (818646059329 : Int) * 1605001902297949397402262998601260545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1492793736919122179021389071252381756932624384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK)) = N3.frac (818646059329) 1099511627776 := root129_rup_cert (818646059329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F04LogUp = N3.frac (818646059329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818646059329 : Int) * 1099511627776 = (818646059329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082F04LogArgument / pow2z q11EdgeS001G011082F04LogK)) = q11EdgeS001G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F04LogY_exact : logCoordinate q11EdgeS001G011082F04LogDown = q11EdgeS001G011082F04LogY := by
  have hBridge1 : q11EdgeS001G011082F04LogDown = N3.frac (12791344677) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12791344677 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4388524507 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082F04LogDown - (1 : Rat)) = N3.frac (-4388524507) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12791344677 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29971213861 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082F04LogDown + (1 : Rat)) = N3.frac (29971213861) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4388524507 : Int) * 17179869184 * (29971213861 : Int) = (-4388524507 : Int) * 17179869184 * (29971213861 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082F04LogDown - (1 : Rat)) / (q11EdgeS001G011082F04LogDown + (1 : Rat))) = N3.frac (-4388524507) (29971213861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082F04LogDown = ((q11EdgeS001G011082F04LogDown - (1 : Rat)) / (q11EdgeS001G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082F04LogDown = N3.frac (-4388524507) (29971213861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt23 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4388524507 : Int) * 29971213861 = (-4388524507 : Int) * 29971213861 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082F04LogDown = q11EdgeS001G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082F04LogH0 : Rat := ((2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908 : Rat) / 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465)
def q11EdgeS001G011082F04LogH1 : Rat := ((761822373948895271405320242299722616518800874762625679519027221860376291015420072523907 : Rat) / 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665)
def q11EdgeS001G011082F04LogH2 : Rat := ((510118319354690240741592386547660908173383238880034085190657854048 : Rat) / 2511477169948188879504037404860913117455777369467587414992373662865)
def q11EdgeS001G011082F04LogH3 : Rat := ((81238127768368400516761841231724514605363455 : Rat) / 559178629172849718321993174803495197721869413)
def q11EdgeS001G011082F04LogH4 : Rat := ((10054342589456640137972 : Rat) / 88929092369878054204779)
def q11EdgeS001G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F04LogP1 : Rat := ((19259147348539593049 : Rat) / 898273660301798527321)
def q11EdgeS001G011082F04LogP2 : Rat := ((370914756592759637181586328762529116401 : Rat) / 806895568791990935529571680813124383437041)
def q11EdgeS001G011082F04LogP3 : Rat := ((7143501950967655306856170561970864687700791937418091496649 : Rat) / 724813036060083370708235903278762804460541809370155098121897161)
def q11EdgeS001G011082F04LogP4 : Rat := ((137577756658266128735077229123424399981397457585028321936134984415289807192801 : Rat) / 651080458936150576177219886333847569010024026407014922679277216137628076132410835681)
def q11EdgeS001G011082F04LogP5 : Rat := ((2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249 : Rat) / 584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601)
def q11EdgeS001G011082F04LogP6 : Rat := ((51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201 : Rat) / 525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921)
theorem q11EdgeS001G011082F04LogH6_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 6 0 = q11EdgeS001G011082F04LogH6 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082F04LogH5_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 5 1 = q11EdgeS001G011082F04LogH5 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898273660301798527321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH6)) = q11EdgeS001G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 5 0 q11EdgeS001G011082F04LogH6 q11EdgeS001G011082F04LogH5 q11EdgeS001G011082F04LogH6_exact hBridge32
theorem q11EdgeS001G011082F04LogH4_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 4 2 = q11EdgeS001G011082F04LogH4 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH4 = N3.frac (10054342589456640137972) (88929092369878054204779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9881010263319783800531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (1 : Int) * (9881010263319783800531 : Int) = (19259147348539593049 : Int) * 898273660301798527321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH5) = N3.frac (19259147348539593049) (9881010263319783800531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9881010263319783800531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88929092369878054204779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9881010263319783800531 + (19259147348539593049 : Int) * 9) * (88929092369878054204779 : Int) = (10054342589456640137972 : Int) * 9 * 9881010263319783800531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH5)) = N3.frac (10054342589456640137972) (88929092369878054204779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88929092369878054204779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88929092369878054204779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10054342589456640137972 : Int) * 88929092369878054204779 = (10054342589456640137972 : Int) * 88929092369878054204779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH5)) = q11EdgeS001G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 4 1 q11EdgeS001G011082F04LogH5 q11EdgeS001G011082F04LogH4 q11EdgeS001G011082F04LogH5_exact hBridge32
theorem q11EdgeS001G011082F04LogH3_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 3 3 = q11EdgeS001G011082F04LogH3 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH3 = N3.frac (81238127768368400516761841231724514605363455) (559178629172849718321993174803495197721869413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH4 = N3.frac (10054342589456640137972) (88929092369878054204779) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88929092369878054204779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79882661310407102617427596400499313960267059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (10054342589456640137972 : Int) * (79882661310407102617427596400499313960267059 : Int) = (193638065423042557047749261603600092156628 : Int) * 898273660301798527321 * 88929092369878054204779 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH4) = N3.frac (193638065423042557047749261603600092156628) (79882661310407102617427596400499313960267059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79882661310407102617427596400499313960267059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559178629172849718321993174803495197721869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79882661310407102617427596400499313960267059 + (193638065423042557047749261603600092156628 : Int) * 7) * (559178629172849718321993174803495197721869413 : Int) = (81238127768368400516761841231724514605363455 : Int) * 7 * 79882661310407102617427596400499313960267059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH4)) = N3.frac (81238127768368400516761841231724514605363455) (559178629172849718321993174803495197721869413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559178629172849718321993174803495197721869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559178629172849718321993174803495197721869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81238127768368400516761841231724514605363455 : Int) * 559178629172849718321993174803495197721869413 = (81238127768368400516761841231724514605363455 : Int) * 559178629172849718321993174803495197721869413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH4)) = q11EdgeS001G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 3 2 q11EdgeS001G011082F04LogH4 q11EdgeS001G011082F04LogH3 q11EdgeS001G011082F04LogH4_exact hBridge32
theorem q11EdgeS001G011082F04LogH2_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 2 4 = q11EdgeS001G011082F04LogH2 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH2 = N3.frac (510118319354690240741592386547660908173383238880034085190657854048) (2511477169948188879504037404860913117455777369467587414992373662865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH3 = N3.frac (81238127768368400516761841231724514605363455) (559178629172849718321993174803495197721869413) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559178629172849718321993174803495197721869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (502295433989637775900807480972182623491155473893517482998474732573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (81238127768368400516761841231724514605363455 : Int) * (502295433989637775900807480972182623491155473893517482998474732573 : Int) = (1564577073010492968156981115095656936445552997303320438436624295 : Int) * 898273660301798527321 * 559178629172849718321993174803495197721869413 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH3) = N3.frac (1564577073010492968156981115095656936445552997303320438436624295) (502295433989637775900807480972182623491155473893517482998474732573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502295433989637775900807480972182623491155473893517482998474732573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2511477169948188879504037404860913117455777369467587414992373662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 502295433989637775900807480972182623491155473893517482998474732573 + (1564577073010492968156981115095656936445552997303320438436624295 : Int) * 5) * (2511477169948188879504037404860913117455777369467587414992373662865 : Int) = (510118319354690240741592386547660908173383238880034085190657854048 : Int) * 5 * 502295433989637775900807480972182623491155473893517482998474732573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH3)) = N3.frac (510118319354690240741592386547660908173383238880034085190657854048) (2511477169948188879504037404860913117455777369467587414992373662865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2511477169948188879504037404860913117455777369467587414992373662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2511477169948188879504037404860913117455777369467587414992373662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510118319354690240741592386547660908173383238880034085190657854048 : Int) * 2511477169948188879504037404860913117455777369467587414992373662865 = (510118319354690240741592386547660908173383238880034085190657854048 : Int) * 2511477169948188879504037404860913117455777369467587414992373662865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH3)) = q11EdgeS001G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 2 3 q11EdgeS001G011082F04LogH3 q11EdgeS001G011082F04LogH2 q11EdgeS001G011082F04LogH3_exact hBridge32
theorem q11EdgeS001G011082F04LogH1_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 1 5 = q11EdgeS001G011082F04LogH1 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH1 = N3.frac (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907) (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH2 = N3.frac (510118319354690240741592386547660908173383238880034085190657854048) (2511477169948188879504037404860913117455777369467587414992373662865) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2511477169948188879504037404860913117455777369467587414992373662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (510118319354690240741592386547660908173383238880034085190657854048 : Int) * (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) = (9824443877641355920631273584128674312223124262523443824462037221415863082485557312352 : Int) * 898273660301798527321 * 2511477169948188879504037404860913117455777369467587414992373662865 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH2) = N3.frac (9824443877641355920631273584128674312223124262523443824462037221415863082485557312352) (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 + (9824443877641355920631273584128674312223124262523443824462037221415863082485557312352 : Int) * 3) * (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) = (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907 : Int) * 3 * 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH2)) = N3.frac (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907) (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907 : Int) * 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 = (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907 : Int) * 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH2)) = q11EdgeS001G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 1 4 q11EdgeS001G011082F04LogH2 q11EdgeS001G011082F04LogH1 q11EdgeS001G011082F04LogH2_exact hBridge32
theorem q11EdgeS001G011082F04LogH0_exact : hsum (q11EdgeS001G011082F04LogY ^ 2) 0 6 = q11EdgeS001G011082F04LogH0 := by
  have hBridge1 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt2 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge6 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge8 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F04LogH0 = N3.frac (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908) (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F04LogH1 = N3.frac (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907) (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665) := rfl
  have hInt19 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19259147348539593049 : Int) * (761822373948895271405320242299722616518800874762625679519027221860376291015420072523907 : Int) * (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) = (14672049353296004711371016147256699515427610957826340015062603377089442423549343612011092988597612103522443 : Int) * 898273660301798527321 * 2255993790213761746454066906146781826619733251500306707083695553916881283798803545634665 := rfl
  have hBridge23 : ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH1) = N3.frac (14672049353296004711371016147256699515427610957826340015062603377089442423549343612011092988597612103522443) (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 + (14672049353296004711371016147256699515427610957826340015062603377089442423549343612011092988597612103522443 : Int) * 1) * (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) = (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908 : Int) * 1 * 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH1)) = N3.frac (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908) (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908 : Int) * 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 = (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908 : Int) * 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F04LogY ^ 2) * q11EdgeS001G011082F04LogH1)) = q11EdgeS001G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 0 5 q11EdgeS001G011082F04LogH1 q11EdgeS001G011082F04LogH0 q11EdgeS001G011082F04LogH1_exact hBridge32
theorem q11EdgeS001G011082F04LogP0_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F04LogP0 := by
  have hBridge1 : q11EdgeS001G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082F04LogP1_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F04LogP1 := by
  have hBridge1 : q11EdgeS001G011082F04LogP1 = N3.frac (19259147348539593049) (898273660301798527321) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19259147348539593049 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 1 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP0 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19259147348539593049 : Int) * 898273660301798527321 = (19259147348539593049 : Int) * 898273660301798527321 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP0 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 0 q11EdgeS001G011082F04LogP0 q11EdgeS001G011082F04LogP1 q11EdgeS001G011082F04LogP0_exact hBridge19
theorem q11EdgeS001G011082F04LogP2_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F04LogP2 := by
  have hBridge1 : q11EdgeS001G011082F04LogP2 = N3.frac (370914756592759637181586328762529116401) (806895568791990935529571680813124383437041) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP1 = N3.frac (19259147348539593049) (898273660301798527321) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806895568791990935529571680813124383437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19259147348539593049 : Int) * (19259147348539593049 : Int) * (806895568791990935529571680813124383437041 : Int) = (370914756592759637181586328762529116401 : Int) * 898273660301798527321 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP1 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (370914756592759637181586328762529116401) (806895568791990935529571680813124383437041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806895568791990935529571680813124383437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806895568791990935529571680813124383437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370914756592759637181586328762529116401 : Int) * 806895568791990935529571680813124383437041 = (370914756592759637181586328762529116401 : Int) * 806895568791990935529571680813124383437041 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP1 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 1 q11EdgeS001G011082F04LogP1 q11EdgeS001G011082F04LogP2 q11EdgeS001G011082F04LogP1_exact hBridge19
theorem q11EdgeS001G011082F04LogP3_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F04LogP3 := by
  have hBridge1 : q11EdgeS001G011082F04LogP3 = N3.frac (7143501950967655306856170561970864687700791937418091496649) (724813036060083370708235903278762804460541809370155098121897161) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP2 = N3.frac (370914756592759637181586328762529116401) (806895568791990935529571680813124383437041) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (806895568791990935529571680813124383437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724813036060083370708235903278762804460541809370155098121897161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370914756592759637181586328762529116401 : Int) * (19259147348539593049 : Int) * (724813036060083370708235903278762804460541809370155098121897161 : Int) = (7143501950967655306856170561970864687700791937418091496649 : Int) * 806895568791990935529571680813124383437041 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP2 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (7143501950967655306856170561970864687700791937418091496649) (724813036060083370708235903278762804460541809370155098121897161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724813036060083370708235903278762804460541809370155098121897161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724813036060083370708235903278762804460541809370155098121897161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7143501950967655306856170561970864687700791937418091496649 : Int) * 724813036060083370708235903278762804460541809370155098121897161 = (7143501950967655306856170561970864687700791937418091496649 : Int) * 724813036060083370708235903278762804460541809370155098121897161 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP2 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 2 q11EdgeS001G011082F04LogP2 q11EdgeS001G011082F04LogP3 q11EdgeS001G011082F04LogP2_exact hBridge19
theorem q11EdgeS001G011082F04LogP4_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F04LogP4 := by
  have hBridge1 : q11EdgeS001G011082F04LogP4 = N3.frac (137577756658266128735077229123424399981397457585028321936134984415289807192801) (651080458936150576177219886333847569010024026407014922679277216137628076132410835681) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP3 = N3.frac (7143501950967655306856170561970864687700791937418091496649) (724813036060083370708235903278762804460541809370155098121897161) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (724813036060083370708235903278762804460541809370155098121897161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651080458936150576177219886333847569010024026407014922679277216137628076132410835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7143501950967655306856170561970864687700791937418091496649 : Int) * (19259147348539593049 : Int) * (651080458936150576177219886333847569010024026407014922679277216137628076132410835681 : Int) = (137577756658266128735077229123424399981397457585028321936134984415289807192801 : Int) * 724813036060083370708235903278762804460541809370155098121897161 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP3 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (137577756658266128735077229123424399981397457585028321936134984415289807192801) (651080458936150576177219886333847569010024026407014922679277216137628076132410835681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651080458936150576177219886333847569010024026407014922679277216137628076132410835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651080458936150576177219886333847569010024026407014922679277216137628076132410835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137577756658266128735077229123424399981397457585028321936134984415289807192801 : Int) * 651080458936150576177219886333847569010024026407014922679277216137628076132410835681 = (137577756658266128735077229123424399981397457585028321936134984415289807192801 : Int) * 651080458936150576177219886333847569010024026407014922679277216137628076132410835681 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP3 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 3 q11EdgeS001G011082F04LogP3 q11EdgeS001G011082F04LogP4 q11EdgeS001G011082F04LogP3_exact hBridge19
theorem q11EdgeS001G011082F04LogP5_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F04LogP5 := by
  have hBridge1 : q11EdgeS001G011082F04LogP5 = N3.frac (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249) (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP4 = N3.frac (137577756658266128735077229123424399981397457585028321936134984415289807192801) (651080458936150576177219886333847569010024026407014922679277216137628076132410835681) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (651080458936150576177219886333847569010024026407014922679277216137628076132410835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137577756658266128735077229123424399981397457585028321936134984415289807192801 : Int) * (19259147348539593049 : Int) * (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 : Int) = (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249 : Int) * 651080458936150576177219886333847569010024026407014922679277216137628076132410835681 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP4 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249) (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249 : Int) * 584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 = (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249 : Int) * 584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP4 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 4 q11EdgeS001G011082F04LogP4 q11EdgeS001G011082F04LogP5 q11EdgeS001G011082F04LogP4_exact hBridge19
theorem q11EdgeS001G011082F04LogP6_exact : (q11EdgeS001G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F04LogP6 := by
  have hBridge1 : q11EdgeS001G011082F04LogP6 = N3.frac (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201) (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921) := rfl
  have hBridge2 : q11EdgeS001G011082F04LogP5 = N3.frac (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249) (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601) := rfl
  have hBridge3 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hInt4 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge8 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge10 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge9.trans hBridge8
  have hInt11 : (584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2649630287363071456696203083305174232893402263889598488340357919456622680364878413123533622440249 : Int) * (19259147348539593049 : Int) * (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 : Int) = (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201 : Int) * 584848426999550808048231174180879825300287068971487113326195269702834783101264095021614522065868720140601 * 898273660301798527321 := rfl
  have hBridge15 : (q11EdgeS001G011082F04LogP5 * (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201) (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201 : Int) * 525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 = (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201 : Int) * 525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 := rfl
  have hBridge19 : (q11EdgeS001G011082F04LogP5 * (q11EdgeS001G011082F04LogY ^ 2)) = q11EdgeS001G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04LogY ^ 2) 5 q11EdgeS001G011082F04LogP5 q11EdgeS001G011082F04LogP6 q11EdgeS001G011082F04LogP5_exact hBridge19
def q11EdgeS001G011082F04LogPositive : QI := ⟨((1062104462731 : Rat) / 274877906944), ((2124208925495 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082F04LogPositive_exact : logPos q11EdgeS001G011082F04LogArgument q11EdgeS001G011082F04LogK = q11EdgeS001G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082F04LogArgument q11EdgeS001G011082F04LogK q11EdgeS001G011082F04LogDown q11EdgeS001G011082F04LogUp q11EdgeS001G011082F04LogY q11EdgeS001G011082F04LogH0 q11EdgeS001G011082F04LogP6 q11EdgeS001G011082F04LogPositive
    q11EdgeS001G011082F04LogDown_exact q11EdgeS001G011082F04LogUp_exact q11EdgeS001G011082F04LogY_exact q11EdgeS001G011082F04LogH0_exact q11EdgeS001G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04LogDown = N3.frac (12791344677) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G011082F04LogUp = N3.frac (818646059329) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F04LogY = N3.frac (-4388524507) (29971213861) := rfl
  have hBridge7 : q11EdgeS001G011082F04LogH0 = N3.frac (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908) (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465) := rfl
  have hBridge8 : q11EdgeS001G011082F04LogP6 = N3.frac (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201) (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12791344677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12791344676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29971213861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29971213860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4388524507 : Int) * 1 < (0 : Int) * 29971213861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4388524506 rfl
  have hBridge16 : q11EdgeS001G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082F04LogY) = N3.frac (4388524507) (29971213861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4388524507) (29971213861))
  have hInt18 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4388524507 : Int) * (2041171848906739554598492034684005294180922304944029187690329212897411965869429432861905411946832727390704908 : Int) * (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) = (-8957732681925727692821746839455051234430722027109799353502312477698312889093038628221583047044606005183758652763180356 : Int) * 29971213861 * 2026499799553443549887121018536748594665494693986202847675266609520322523445880089249894318958235115287182465 := rfl
  have hBridge22 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0) = N3.frac (-8957732681925727692821746839455051234430722027109799353502312477698312889093038628221583047044606005183758652763180356) (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8957732681925727692821746839455051234430722027109799353502312477698312889093038628221583047044606005183758652763180356 : Int) * (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) = (-17915465363851455385643493678910102468861444054219598707004624955396625778186077256443166094089212010367517305526360712 : Int) * 1 * 60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) = N3.frac (-17915465363851455385643493678910102468861444054219598707004624955396625778186077256443166094089212010367517305526360712) (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15745495205817407711810699098837413330039669641461624050600819113303057628102314350908518083150415215090831719198426078964133835793564981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4388524507 : Int) * (51029620123478697643846162350829845090550742539089743911060704193583176975096795217791188136460563937796200778229201 : Int) * (15745495205817407711810699098837413330039669641461624050600819113303057628102314350908518083150415215090831719198426078964133835793564981 : Int) = (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 29971213861 * 525353937242635716675909881955028145399401634247396558944490563731827679280070596100589416936275726743439813166612473859859921 := rfl
  have hBridge32 : ((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) = N3.frac (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907) (15745495205817407711810699098837413330039669641461624050600819113303057628102314350908518083150415215090831719198426078964133835793564981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29971213861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4388524507 : Int) * (-4388524507 : Int) * (898273660301798527321 : Int) = (19259147348539593049 : Int) * 29971213861 * 29971213861 := rfl
  have hBridge37 : (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) = N3.frac (19259147348539593049) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082F04LogY ^ 2) = (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogY) := pow_two q11EdgeS001G011082F04LogY
  have hBridge39 : (q11EdgeS001G011082F04LogY ^ 2) = N3.frac (19259147348539593049) (898273660301798527321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898273660301798527321 - (19259147348539593049 : Int) * 1) * (898273660301798527321 : Int) = (879014512953258934272 : Int) * 1 * 898273660301798527321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2)) = N3.frac (879014512953258934272) (898273660301798527321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15745495205817407711810699098837413330039669641461624050600819113303057628102314350908518083150415215090831719198426078964133835793564981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898273660301798527321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15407908982769658346977262610427357614285702098049435929058815658134431486162432115387714555949214897250643030410918459850675090087739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (879014512953258934272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 898273660301798527321 * (15407908982769658346977262610427357614285702098049435929058815658134431486162432115387714555949214897250643030410918459850675090087739392 : Int) = (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 15745495205817407711810699098837413330039669641461624050600819113303057628102314350908518083150415215090831719198426078964133835793564981 * (879014512953258934272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))) = N3.frac (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907) (15407908982769658346977262610427357614285702098049435929058815658134431486162432115387714555949214897250643030410918459850675090087739392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15407908982769658346977262610427357614285702098049435929058815658134431486162432115387714555949214897250643030410918459850675090087739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * (7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 : Int) = (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 1 * 15407908982769658346977262610427357614285702098049435929058815658134431486162432115387714555949214897250643030410918459850675090087739392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2)))) = N3.frac (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907) (7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G011082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818646059329 : Int) * 17179869184 - (12791344677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818646059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12791344677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (818646059328 : Int) = (1 : Int) * 1099511627776 * (12791344677 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) / q11EdgeS001G011082F04LogDown) = N3.frac (1) (818646059328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17915465363851455385643493678910102468861444054219598707004624955396625778186077256443166094089212010367517305526360712 : Int) * 7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 - (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365) * (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) = (-2624659010448133992300337637857496985406909434362817434534256211520701527872090809688532490545562260759509643478136707894402470739811074529 : Int) * 60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 * 7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) = N3.frac (-2624659010448133992300337637857496985406909434362817434534256211520701527872090809688532490545562260759509643478136707894402470739811074529) (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2624659010448133992300337637857496985406909434362817434534256211520701527872090809688532490545562260759509643478136707894402470739811074529 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) * (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Int) = (3278862298027985783104149113345090227511405184027673065695155834776416768319830277919225519614697844820998458722381498214930676223122716416040946706451951 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogK : Rat) * L2.lo)) = N3.frac (3278862298027985783104149113345090227511405184027673065695155834776416768319830277919225519614697844820998458722381498214930676223122716416040946706451951) (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17915465363851455385643493678910102468861444054219598707004624955396625778186077256443166094089212010367517305526360712 : Int) * 7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 + (223944738494786630702462041214517506966895567759842746626043928718217444298130414510437031545504845080059050686751320651528907 : Int) * 60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365) * (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) = (-2624659009930821646377380520934809670201373993269288673009019466814540052533008513359851233026452717889393451343200300808006920034779299359 : Int) * 60736658881689888932657926456153037418310745230821236131002622234125964975891658814270349705146211367392136090644147365 * 7703954491384829173488631305213678807142851049024717964529407829067215743081216057693857277974607448625321515205459229925337545043869696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) = N3.frac (-2624659009930821646377380520934809670201373993269288673009019466814540052533008513359851233026452717889393451343200300808006920034779299359) (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818646059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2624659009930821646377380520934809670201373993269288673009019466814540052533008513359851233026452717889393451343200300808006920034779299359 : Int) * 818646059328 + (1 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) * (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) = (-2624659009919952397895498604010658081014526056865842467911862584297667142775266285246688895399515997469139858813148106419802840680342650399 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 * 818646059328 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) / q11EdgeS001G011082F04LogDown)) = N3.frac (-2624659009919952397895498604010658081014526056865842467911862584297667142775266285246688895399515997469139858813148106419802840680342650399) (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2624659009919952397895498604010658081014526056865842467911862584297667142775266285246688895399515997469139858813148106419802840680342650399 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880) * (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Int) = (3278862298078357105207480434915690333804574166766368759736970027070802266423068700379522093277036014926950551427283444387031993453332282207493601467494929 : Int) * 8898067437549477695379369157521799022249992961623549249031466042572634183258804546636405156060671603162246350062305410563764864525669498880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) / q11EdgeS001G011082F04LogDown)) + ((q11EdgeS001G011082F04LogK : Rat) * L2.hi)) = N3.frac (3278862298078357105207480434915690333804574166766368759736970027070802266423068700379522093277036014926950551427283444387031993453332282207493601467494929) (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248417850924 : Int) * 848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 ≤ (3278862298027985783104149113345090227511405184027673065695155834776416768319830277919225519614697844820998458722381498214930676223122716416040946706451951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11169694440971505424209047074065423531855880273118471722812217276945039475850090653791418576990120729367041820988555449751850297906150679050685540990976 rfl
  have hInt115 : (3278862298027985783104149113345090227511405184027673065695155834776416768319830277919225519614697844820998458722381498214930676223122716416040946706451951 : Int) * 1099511627776 < ((4248417850924 : Int)+1) * 848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837416143643199569956056108481831242255840286873902750299384175027726647007419080740213894920617263300235614549394269501779070162381849320949314459009023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogK : Rat) * L2.lo))) = N3.frac (4248417850924) 1099511627776 := root129_rdn_cert (4248417850924 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248417850990 : Int)-1) * 848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 < (3278862298078357105207480434915690333804574166766368759736970027070802266423068700379522093277036014926950551427283444387031993453332282207493601467494929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236944578032881058042797711501631827788954034753926218018521922613523794410398389236377240605077995045588027903556479781717425345460334629971737815547903 rfl
  have hInt119 : (3278862298078357105207480434915690333804574166766368759736970027070802266423068700379522093277036014926950551427283444387031993453332282207493601467494929 : Int) * 1099511627776 ≤ (4248417850990 : Int) * 848585838084171075380265155555896665787696167147021222022196392304671686483269171394005313497607384029602656370382824951530920460288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611641260051290017337467444054264837998742132393095004003674469691147892072870782157628072892529388984014628466826345169813495114827665370028262184452096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) / q11EdgeS001G011082F04LogDown)) + ((q11EdgeS001G011082F04LogK : Rat) * L2.hi))) = N3.frac (4248417850990) 1099511627776 := root129_rup_cert (4248417850990 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082F04LogPositive.lo = N3.frac (1062104462731) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G011082F04LogPositive.hi = N3.frac (2124208925495) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248417850924 : Int) * 274877906944 = (1062104462731 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogK : Rat) * L2.lo))) = q11EdgeS001G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248417850990 : Int) * 549755813888 = (2124208925495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082F04LogY * q11EdgeS001G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082F04LogY) * q11EdgeS001G011082F04LogP6) / ((1 : Rat) - (q11EdgeS001G011082F04LogY ^ 2))))) + ((q11EdgeS001G011082F04LogUp - q11EdgeS001G011082F04LogDown) / q11EdgeS001G011082F04LogDown)) + ((q11EdgeS001G011082F04LogK : Rat) * L2.hi))) = q11EdgeS001G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082F04LogValue : QI := ⟨((1062104462731 : Rat) / 274877906944), ((2124208925495 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082F04LogValue_exact : logI q11EdgeS001G011082F04LogArgument = q11EdgeS001G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082F04LogArgument q11EdgeS001G011082F04LogK q11EdgeS001G011082F04LogPositive q11EdgeS001G011082F04LogValue q11EdgeS001G011082F04LogK_exact q11EdgeS001G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04LogArgument = N3.frac (1195010993369826019337682438211020412887766841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (1195010993369826019337682438211020412887766841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195010993369826019337682438211020412887766840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F04LogPositive.lo = N3.frac (1062104462731) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G011082F04LogPositive.hi = N3.frac (2124208925495) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G011082F04LogValue.lo = N3.frac (1062104462731) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G011082F04LogValue.hi = N3.frac (2124208925495) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1062104462731 : Int) * 274877906944 = (1062104462731 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G011082F04LogPositive.lo = q11EdgeS001G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124208925495 : Int) * 549755813888 = (2124208925495 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G011082F04LogPositive.hi = q11EdgeS001G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082F04AtanMagnitude : Rat := ((34565969213758423427029 : Rat) / 452510423450000000000)
def q11EdgeS001G011082F04AtanReduced : Rat := ((452510423450000000000 : Rat) / 34565969213758423427029)
def q11EdgeS001G011082F04AtanRatio : Rat := ((452510423450000000000 : Rat) / 34565969213758423427029)
def q11EdgeS001G011082F04AtanDown : Rat := ((1799242447 : Rat) / 137438953472)
def q11EdgeS001G011082F04AtanUp : Rat := ((14393939577 : Rat) / 1099511627776)
def q11EdgeS001G011082F04AtanIndex : Nat := 0
theorem q11EdgeS001G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082F04AtanArgument = q11EdgeS001G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082F04AtanArgument = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (34565969213758423427029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34565969213758423427029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082F04AtanMagnitude = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34565969213758423427029 : Int) * 452510423450000000000 = (34565969213758423427029 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082F04AtanArgument = q11EdgeS001G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082F04AtanMagnitude = q11EdgeS001G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G011082F04AtanMagnitude = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (34565969213758423427029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34113458790308423427028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (34565969213758423427029 : Int) = (452510423450000000000 : Int) * 1 * (34565969213758423427029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082F04AtanMagnitude) = N3.frac (452510423450000000000) (34565969213758423427029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082F04AtanReduced = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hInt14 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 34565969213758423427029 = (452510423450000000000 : Int) * 34565969213758423427029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082F04AtanMagnitude) = q11EdgeS001G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082F04AtanIndex_exact : atIdx q11EdgeS001G011082F04AtanReduced = q11EdgeS001G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G011082F04AtanReduced = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34565969213758423427029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34565969213758423427028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 34565969213758423427029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30945885826158423427028 rfl
  have hBridge13 : q11EdgeS001G011082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082F04AtanIndex]
theorem q11EdgeS001G011082F04AtanRatio_exact : (q11EdgeS001G011082F04AtanReduced - (q11EdgeS001G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082F04AtanReduced * ((q11EdgeS001G011082F04AtanIndex : Rat) / 4)) = q11EdgeS001G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G011082F04AtanReduced = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 34565969213758423427029) * (34565969213758423427029 : Int) = (452510423450000000000 : Int) * 34565969213758423427029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082F04AtanReduced - ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (34565969213758423427029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34565969213758423427029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082F04AtanReduced * ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082F04AtanReduced * ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (34565969213758423427029 : Int) = (452510423450000000000 : Int) * 34565969213758423427029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F04AtanReduced - ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F04AtanReduced * ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (34565969213758423427029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082F04AtanRatio = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hInt35 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34565969213758423427029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 34565969213758423427029 = (452510423450000000000 : Int) * 34565969213758423427029 := rfl
  have hBridge38 : ((q11EdgeS001G011082F04AtanReduced - ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F04AtanReduced * ((q11EdgeS001G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082F04AtanDown_exact : rdn q11EdgeS001G011082F04AtanRatio = q11EdgeS001G011082F04AtanDown := by
  have hBridge1 : q11EdgeS001G011082F04AtanRatio = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hInt2 : 0 < (34565969213758423427029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14393939576 : Int) * 34565969213758423427029 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24401567077521728800296 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((14393939576 : Int)+1) * 34565969213758423427029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10164402136236694626732 rfl
  have hBridge5 : (rdn q11EdgeS001G011082F04AtanRatio) = N3.frac (14393939576) 1099511627776 := root129_rdn_cert (14393939576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14393939576 : Int) * 137438953472 = (1799242447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082F04AtanRatio) = q11EdgeS001G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082F04AtanUp_exact : rup q11EdgeS001G011082F04AtanRatio = q11EdgeS001G011082F04AtanUp := by
  have hBridge1 : q11EdgeS001G011082F04AtanRatio = N3.frac (452510423450000000000) (34565969213758423427029) := rfl
  have hInt2 : 0 < (34565969213758423427029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14393939577 : Int)-1) * 34565969213758423427029 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24401567077521728800295 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (14393939577 : Int) * 34565969213758423427029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10164402136236694626733 rfl
  have hBridge5 : (rup q11EdgeS001G011082F04AtanRatio) = N3.frac (14393939577) 1099511627776 := root129_rup_cert (14393939577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F04AtanUp = N3.frac (14393939577) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14393939577 : Int) * 1099511627776 = (14393939577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082F04AtanRatio) = q11EdgeS001G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082F04AtanH0 : Rat := ((8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G011082F04AtanH1 : Rat := ((147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G011082F04AtanH2 : Rat := ((4670239062905809476454510865793653512797062198493765106808898859402597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G011082F04AtanH3 : Rat := ((35319672476582047764130344519865794728280753535 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G011082F04AtanH4 : Rat := ((207754989785816610472343 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F04AtanP1 : Rat := ((3237273383086547809 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G011082F04AtanP2 : Rat := ((10479938956840622525872826217242700481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G011082F04AtanP3 : Rat := ((33926427441351948831326630597874708839922710970873796129 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G011082F04AtanP4 : Rat := ((109829120539105715449078144982804601737955016109820070824449524277477631361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G011082F04AtanP5 : Rat := ((355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G011082F04AtanP6 : Rat := ((1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G011082F04AtanH6_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 6 0 = q11EdgeS001G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082F04AtanH5_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 5 1 = q11EdgeS001G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3237273383086547809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH6)) = q11EdgeS001G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 5 0 q11EdgeS001G011082F04AtanH6 q11EdgeS001G011082F04AtanH5 q11EdgeS001G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d080e5f51cc65e6 : q11EdgeS001G011082F04AtanH4 = N3.frac (207754989785816610472343) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanH4_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 4 2 = q11EdgeS001G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH4 = N3.frac (207754989785816610472343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1d080e5f51cc65e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3237273383086547809 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-3237273383086547809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH5) = N3.frac (-3237273383086547809) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-3237273383086547809 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207754989785816610472343 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH5)) = N3.frac (207754989785816610472343) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207754989785816610472343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207754989785816610472343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH5)) = q11EdgeS001G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 4 1 q11EdgeS001G011082F04AtanH5 q11EdgeS001G011082F04AtanH4 q11EdgeS001G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c42a073b58f56846 : q11EdgeS001G011082F04AtanH3 = N3.frac (35319672476582047764130344519865794728280753535) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanH3_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 3 3 = q11EdgeS001G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH3 = N3.frac (35319672476582047764130344519865794728280753535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c42a073b58f56846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH4 = N3.frac (207754989785816610472343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1d080e5f51cc65e6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3237273383086547809 : Int) * (207754989785816610472343 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-672559698637041723176174858458556741746487 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH4) = N3.frac (-672559698637041723176174858458556741746487) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-672559698637041723176174858458556741746487 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35319672476582047764130344519865794728280753535 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH4)) = N3.frac (35319672476582047764130344519865794728280753535) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35319672476582047764130344519865794728280753535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35319672476582047764130344519865794728280753535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH4)) = q11EdgeS001G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 3 2 q11EdgeS001G011082F04AtanH4 q11EdgeS001G011082F04AtanH3 q11EdgeS001G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc53d2d6a3b3a077 : q11EdgeS001G011082F04AtanH2 = N3.frac (4670239062905809476454510865793653512797062198493765106808898859402597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanH2_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 2 4 = q11EdgeS001G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH2 = N3.frac (4670239062905809476454510865793653512797062198493765106808898859402597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc53d2d6a3b3a077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH3 = N3.frac (35319672476582047764130344519865794728280753535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c42a073b58f56846
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3237273383086547809 : Int) * (35319672476582047764130344519865794728280753535 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-114339435607773594309899606499500282114614542277815108460323254815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH3) = N3.frac (-114339435607773594309899606499500282114614542277815108460323254815) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-114339435607773594309899606499500282114614542277815108460323254815 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670239062905809476454510865793653512797062198493765106808898859402597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH3)) = N3.frac (4670239062905809476454510865793653512797062198493765106808898859402597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670239062905809476454510865793653512797062198493765106808898859402597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670239062905809476454510865793653512797062198493765106808898859402597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH3)) = q11EdgeS001G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 2 3 q11EdgeS001G011082F04AtanH3 q11EdgeS001G011082F04AtanH2 q11EdgeS001G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48510e138cc0df10 : q11EdgeS001G011082F04AtanH1 = N3.frac (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanH1_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 1 5 = q11EdgeS001G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH1 = N3.frac (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48510e138cc0df10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH2 = N3.frac (4670239062905809476454510865793653512797062198493765106808898859402597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc53d2d6a3b3a077
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3237273383086547809 : Int) * (4670239062905809476454510865793653512797062198493765106808898859402597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-15118840610996038612596064219676654690903513093417067666642958815238047727159544819259973 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH2) = N3.frac (-15118840610996038612596064219676654690903513093417067666642958815238047727159544819259973) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-15118840610996038612596064219676654690903513093417067666642958815238047727159544819259973 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH2)) = N3.frac (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH2)) = q11EdgeS001G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 1 4 q11EdgeS001G011082F04AtanH2 q11EdgeS001G011082F04AtanH1 q11EdgeS001G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3d4a1a10bb8e0fe : q11EdgeS001G011082F04AtanH0 = N3.frac (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanH0_exact : hsum (-q11EdgeS001G011082F04AtanDown ^ 2) 0 6 = q11EdgeS001G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge8 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (-3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F04AtanH0 = N3.frac (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3d4a1a10bb8e0fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F04AtanH1 = N3.frac (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48510e138cc0df10
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3237273383086547809 : Int) * (147033415701034718313890827067832309346211971154666356025129745728954162028938708932794738107 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-475987363073259399135172167537548895901832926848290039158761778209890169596920648751556381329669018810889657563 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH1) = N3.frac (-475987363073259399135172167537548895901832926848290039158761778209890169596920648751556381329669018810889657563) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-475987363073259399135172167537548895901832926848290039158761778209890169596920648751556381329669018810889657563 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH1)) = N3.frac (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F04AtanDown ^ 2)) * q11EdgeS001G011082F04AtanH1)) = q11EdgeS001G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F04AtanDown ^ 2) 0 5 q11EdgeS001G011082F04AtanH1 q11EdgeS001G011082F04AtanH0 q11EdgeS001G011082F04AtanH1_exact hBridge33
theorem q11EdgeS001G011082F04AtanP0_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d2ec6413055e0a5 : q11EdgeS001G011082F04AtanP1 = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP1_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP1 = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2d2ec6413055e0a5
  have hBridge2 : q11EdgeS001G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP0 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3237273383086547809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (3237273383086547809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP0 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 0 q11EdgeS001G011082F04AtanP0 q11EdgeS001G011082F04AtanP1 q11EdgeS001G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3aee8dd0de1c928 : q11EdgeS001G011082F04AtanP2 = N3.frac (10479938956840622525872826217242700481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP2_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP2 = N3.frac (10479938956840622525872826217242700481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d3aee8dd0de1c928
  have hBridge2 : q11EdgeS001G011082F04AtanP1 = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2d2ec6413055e0a5
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3237273383086547809 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (10479938956840622525872826217242700481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP1 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (10479938956840622525872826217242700481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10479938956840622525872826217242700481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (10479938956840622525872826217242700481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP1 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 1 q11EdgeS001G011082F04AtanP1 q11EdgeS001G011082F04AtanP2 q11EdgeS001G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_76a4cfad0e09472d : q11EdgeS001G011082F04AtanP3 = N3.frac (33926427441351948831326630597874708839922710970873796129) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP3_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP3 = N3.frac (33926427441351948831326630597874708839922710970873796129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_76a4cfad0e09472d
  have hBridge2 : q11EdgeS001G011082F04AtanP2 = N3.frac (10479938956840622525872826217242700481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d3aee8dd0de1c928
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10479938956840622525872826217242700481 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (33926427441351948831326630597874708839922710970873796129 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP2 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (33926427441351948831326630597874708839922710970873796129) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33926427441351948831326630597874708839922710970873796129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (33926427441351948831326630597874708839922710970873796129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP2 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 2 q11EdgeS001G011082F04AtanP2 q11EdgeS001G011082F04AtanP3 q11EdgeS001G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51263edcbf2a266d : q11EdgeS001G011082F04AtanP4 = N3.frac (109829120539105715449078144982804601737955016109820070824449524277477631361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP4_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP4 = N3.frac (109829120539105715449078144982804601737955016109820070824449524277477631361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_51263edcbf2a266d
  have hBridge2 : q11EdgeS001G011082F04AtanP3 = N3.frac (33926427441351948831326630597874708839922710970873796129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_76a4cfad0e09472d
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33926427441351948831326630597874708839922710970873796129 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (109829120539105715449078144982804601737955016109820070824449524277477631361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP3 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (109829120539105715449078144982804601737955016109820070824449524277477631361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109829120539105715449078144982804601737955016109820070824449524277477631361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (109829120539105715449078144982804601737955016109820070824449524277477631361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP3 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 3 q11EdgeS001G011082F04AtanP3 q11EdgeS001G011082F04AtanP4 q11EdgeS001G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_971a24aa937c3301 : q11EdgeS001G011082F04AtanP5 = N3.frac (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP5_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP5 = N3.frac (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_971a24aa937c3301
  have hBridge2 : q11EdgeS001G011082F04AtanP4 = N3.frac (109829120539105715449078144982804601737955016109820070824449524277477631361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_51263edcbf2a266d
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109829120539105715449078144982804601737955016109820070824449524277477631361 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP4 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP4 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 4 q11EdgeS001G011082F04AtanP4 q11EdgeS001G011082F04AtanP5 q11EdgeS001G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b3d456e0b473174 : q11EdgeS001G011082F04AtanP6 = N3.frac (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanP6_exact : (q11EdgeS001G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G011082F04AtanP6 = N3.frac (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8b3d456e0b473174
  have hBridge2 : q11EdgeS001G011082F04AtanP5 = N3.frac (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_971a24aa937c3301
  have hBridge3 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1799242447 : Int) * (1799242447 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3237273383086547809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F04AtanDown ^ 2) = (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanDown) := pow_two q11EdgeS001G011082F04AtanDown
  have hBridge10 : (q11EdgeS001G011082F04AtanDown ^ 2) = N3.frac (3237273383086547809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355546888609051012993529069131343494414243395459194318984029941084571572340159361303804238049 : Int) * (3237273383086547809 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F04AtanP5 * (q11EdgeS001G011082F04AtanDown ^ 2)) = N3.frac (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F04AtanP5 * (q11EdgeS001G011082F04AtanDown ^ 2)) = q11EdgeS001G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F04AtanDown ^ 2) 5 q11EdgeS001G011082F04AtanP5 q11EdgeS001G011082F04AtanP6 q11EdgeS001G011082F04AtanP5_exact hBridge19
def q11EdgeS001G011082F04AtanSeries : QI := ⟨((3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Rat) / (45045 * 2 ^ 481)), ((3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G011082F04AtanShifted : QI := ⟨((3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Rat) / (45045 * 2 ^ 481)), ((3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G011082F04AtanPositive : QI := ⟨((8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G011082F04AtanValue : QI := ⟨((856357854397 : Rat) / 549755813888), ((428178927199 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0f2f9c138ea18a8a : q11EdgeS001G011082F04AtanSeries.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44564915cccd78e6 : q11EdgeS001G011082F04AtanSeries.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanSeries_exact : atser q11EdgeS001G011082F04AtanRatio = q11EdgeS001G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082F04AtanRatio q11EdgeS001G011082F04AtanDown q11EdgeS001G011082F04AtanUp q11EdgeS001G011082F04AtanH0 q11EdgeS001G011082F04AtanP6 q11EdgeS001G011082F04AtanSeries
    q11EdgeS001G011082F04AtanDown_exact q11EdgeS001G011082F04AtanUp_exact q11EdgeS001G011082F04AtanH0_exact q11EdgeS001G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04AtanDown = N3.frac (1799242447) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G011082F04AtanUp = N3.frac (14393939577) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F04AtanH0 = N3.frac (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3d4a1a10bb8e0fe
  have hBridge7 : q11EdgeS001G011082F04AtanP6 = N3.frac (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8b3d456e0b473174
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1799242447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1799242447 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1799242447 : Int) * (8332528863131730846469204302136516518157399959807695942409622771773512884381052174111406681727571252330979514786597 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (14992239621399263491546632458719033308185440234842100496853060752232697851879792394182877408643665487410846036091509469082859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) = N3.frac (14992239621399263491546632458719033308185440234842100496853060752232697851879792394182877408643665487410846036091509469082859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1799242447 : Int) * (1151002478933318541459019229479485697608566632871549335741525547561456600486525675616811431910307189935055384641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) = N3.frac (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat)) = N3.frac (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((14992239621399263491546632458719033308185440234842100496853060752232697851879792394182877408643665487410846036091509469082859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) - ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat))) = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((14992239621399263491546632458719033308185440234842100496853060752232697851879792394182877408643665487410846036091509469082859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2070932516699050002365196708668724382866739476690357063520806985707490056743677847125120035087874992940442821341999056527 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3681540194344801426627581596808067241062934102314500210417642478568834445351180680648271898224578254120829989210618673106998661599933987876383982983 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) + ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat))) = N3.frac (3681540194344801426627581596808067241062934102314500210417642478568834445351180680648271898224578254120829989210618673106998661599933987876383982983) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14393939577 : Int) * 137438953472 - (1799242447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G011082F04AtanUp - q11EdgeS001G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3681540194344801426627581596808067241062934102314500210417642478568834445351180680648271898224578254120829989210618673106998661599933987876383982983 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) + ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F04AtanUp - q11EdgeS001G011082F04AtanDown)) = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082F04AtanSeries.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f2f9c138ea18a8a
  have hBridge52 : q11EdgeS001G011082F04AtanSeries.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44564915cccd78e6
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) - ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat))) = q11EdgeS001G011082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanH0) + ((q11EdgeS001G011082F04AtanDown * q11EdgeS001G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F04AtanUp - q11EdgeS001G011082F04AtanDown)) = q11EdgeS001G011082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_856adfbe50005c45 : q11EdgeS001G011082F04AtanShifted.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91e4315c525084b0 : q11EdgeS001G011082F04AtanShifted.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanShifted_exact : atanS q11EdgeS001G011082F04AtanReduced = q11EdgeS001G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082F04AtanReduced q11EdgeS001G011082F04AtanRatio q11EdgeS001G011082F04AtanIndex q11EdgeS001G011082F04AtanSeries q11EdgeS001G011082F04AtanShifted
    q11EdgeS001G011082F04AtanIndex_exact q11EdgeS001G011082F04AtanRatio_exact q11EdgeS001G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04AtanSeries.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f2f9c138ea18a8a
  have hBridge5 : q11EdgeS001G011082F04AtanSeries.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44564915cccd78e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082F04AtanSeries.lo) = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082F04AtanSeries.hi) = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082F04AtanShifted.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_856adfbe50005c45
  have hBridge17 : q11EdgeS001G011082F04AtanShifted.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91e4315c525084b0
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082F04AtanSeries.lo) = q11EdgeS001G011082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082F04AtanSeries.hi) = q11EdgeS001G011082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40cc154963cf40c5 : q11EdgeS001G011082F04AtanPositive.lo = N3.frac (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea23323c31d1b705 : q11EdgeS001G011082F04AtanPositive.hi = N3.frac (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F04AtanPositive_exact : atanP q11EdgeS001G011082F04AtanMagnitude = q11EdgeS001G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082F04AtanMagnitude q11EdgeS001G011082F04AtanReduced q11EdgeS001G011082F04AtanShifted q11EdgeS001G011082F04AtanPositive
    q11EdgeS001G011082F04AtanReduced_exact q11EdgeS001G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04AtanMagnitude = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (34565969213758423427029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34113458790308423427028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082F04AtanShifted.lo = N3.frac (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_856adfbe50005c45
  have hBridge24 : q11EdgeS001G011082F04AtanShifted.hi = N3.frac (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91e4315c525084b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3681540194600586194876766068564272638924771323017310953325144369392113554898773623875365722101361659428654050231591702683203817732872004519828882823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F04AtanShifted.hi) = N3.frac (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3681540194344801426627567245245726516646417711501309136157669212064260981176730481455860945318485020433349412128775514133297584331182087822922250873 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F04AtanShifted.lo) = N3.frac (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082F04AtanPositive.lo = N3.frac (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40cc154963cf40c5
  have hBridge46 : q11EdgeS001G011082F04AtanPositive.hi = N3.frac (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea23323c31d1b705
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F04AtanShifted.hi) = q11EdgeS001G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F04AtanShifted.lo) = q11EdgeS001G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082F04AtanValue_exact : atanI q11EdgeS001G011082F04AtanArgument = q11EdgeS001G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082F04AtanArgument q11EdgeS001G011082F04AtanMagnitude q11EdgeS001G011082F04AtanPositive q11EdgeS001G011082F04AtanValue
    q11EdgeS001G011082F04AtanMagnitude_exact q11EdgeS001G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04AtanArgument = N3.frac (34565969213758423427029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (34565969213758423427029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34565969213758423427029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F04AtanPositive.lo = N3.frac (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40cc154963cf40c5
  have hBridge10 : q11EdgeS001G011082F04AtanPositive.hi = N3.frac (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea23323c31d1b705
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712715708794 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1226900042539537301464955077446331364838797773664501886358269669584471847276791630892999206434517986542657075573565021790616427752552137841277497393967892858404864 rfl
  have hInt13 : (8355838597310438387095569354645651735917553656033020730457097305610161824383840150417079411755905123324491363211226059992838439626422367166573009834560959186450389 : Int) * 1099511627776 < ((1712715708794 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4137295340493599831659741547921145145874611777435032167079944641875064513469071038415441513646620465639899233644412934154415847045785448051279302606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G011082F04AtanPositive.lo) = N3.frac (1712715708794) 1099511627776 := root129_rdn_cert (1712715708794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712715708796 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1226900072029814262077956933310619163825291413648744637126232853443209623822491149791904643519570920190143072626054775058980954483764186242666203411404597911093247 rfl
  have hInt17 : (8355838597315317094402534046910368548488205551244742791225070846692377874124184205495256930152935764166518961062555217764117779884550104783687290012530613424506923 : Int) * 1099511627776 ≤ (1712715708796 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4137295311003322871046739692056857346888118137450789416311981458016326736923371519516536076561567531992413236591923180886051320314573399649890596588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G011082F04AtanPositive.hi) = N3.frac (1712715708796) 1099511627776 := root129_rup_cert (1712715708796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082F04AtanValue.lo = N3.frac (856357854397) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G011082F04AtanValue.hi = N3.frac (428178927199) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712715708794 : Int) * 549755813888 = (856357854397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082F04AtanPositive.lo) = q11EdgeS001G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712715708796 : Int) * 274877906944 = (428178927199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082F04AtanPositive.hi) = q11EdgeS001G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082F04 : EV := ⟨⟨((7227646712331 : Rat) / 1099511627776), ((451727919535 : Rat) / 68719476736)⟩, ⟨((1062104462731 : Rat) / 549755813888), ((2124208925495 : Rat) / 1099511627776)⟩, ⟨((856357854397 : Rat) / 549755813888), ((428178927199 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G011082F04AtU_exact : edge q11EdgeS001G011082F04U q11EdgeS001G011082Y = q11EdgeS001G011082F04 := by
  refine q11Edge082_exact q11EdgeS001G011082F04U q11EdgeS001G011082Y q11EdgeS001G011082F04LogArgument q11EdgeS001G011082F04AtanArgument q11EdgeS001G011082F04LogValue q11EdgeS001G011082F04AtanValue q11EdgeS001G011082F04
    q11EdgeS001G011082F04LogArgument_exact q11EdgeS001G011082F04AtanArgument_exact q11EdgeS001G011082F04LogValue_exact q11EdgeS001G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F04U = N3.frac (34565969213758423427029) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (34565969213758423427029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34565969213758423427029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082F04LogValue.lo = N3.frac (1062104462731) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G011082F04LogValue.hi = N3.frac (2124208925495) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1062104462731 : Int) * (549755813888 : Int) = (1062104462731 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) = N3.frac (1062104462731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124208925495 : Int) * (1099511627776 : Int) = (2124208925495 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) = N3.frac (2124208925495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082F04AtanValue.lo = N3.frac (856357854397) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G011082F04AtanValue.hi = N3.frac (428178927199) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1062104462731 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512348648843 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (512348648843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34565969213758423427029 : Int) * (512348648843 : Int) * (2753072318039222382303106826240000 : Int) = (17709827622617863288648185755777447 : Int) * 5007809373708773605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (17709827622617863288648185755777447) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (856357854397 : Int) * (4301675496936284972348604416 : Int) = (605485711434249866265078125 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.lo) = N3.frac (605485711434249866265078125) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17709827622617863288648185755777447 : Int) * 4301675496936284972348604416 + (605485711434249866265078125 : Int) * 2753072318039222382303106826240000) * (2753072318039222382303106826240000 : Int) = (18097338477935783203057835755777447 : Int) * 2753072318039222382303106826240000 * 4301675496936284972348604416 := rfl
  have hBridge57 : ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.lo)) = N3.frac (18097338477935783203057835755777447) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124208925495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024697297719 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024697297719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34565969213758423427029 : Int) * (1024697297719 : Int) * (5506144636078444764606213652480000 : Int) = (35419655246376403561350399484646851 : Int) * 5007809373708773605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (35419655246376403561350399484646851) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (428178927199 : Int) * (2150837748468142486174302208 : Int) = (302742855717478456900859375 : Int) * 1001561874741754721 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.hi) = N3.frac (302742855717478456900859375) (2150837748468142486174302208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35419655246376403561350399484646851 : Int) * 2150837748468142486174302208 + (302742855717478456900859375 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (36194676957013148411016599484646851 : Int) * 5506144636078444764606213652480000 * 2150837748468142486174302208 := rfl
  have hBridge77 : ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.hi)) = N3.frac (36194676957013148411016599484646851) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2753072318039222382303106826240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7227646712331 : Int) * 2753072318039222382303106826240000 ≤ (18097338477935783203057835755777447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2740374230720483905896264994127872 rfl
  have hInt80 : (18097338477935783203057835755777447 : Int) * 1099511627776 < ((7227646712331 : Int)+1) * 2753072318039222382303106826240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12698087318738476406841832112127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.lo))) = N3.frac (7227646712331) 1099511627776 := root129_rdn_cert (7227646712331 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7227646712560 : Int)-1) * 5506144636078444764606213652480000 < (36194676957013148411016599484646851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5262459883964486788845786026213375 rfl
  have hInt84 : (36194676957013148411016599484646851 : Int) * 1099511627776 ≤ (7227646712560 : Int) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243684752113957975760427626266624 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.hi))) = N3.frac (7227646712560) 1099511627776 := root129_rup_cert (7227646712560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082F04.g.lo = N3.frac (7227646712331) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7227646712331 : Int) * 1099511627776 = (7227646712331 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.lo))) = q11EdgeS001G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082F04.g.hi = N3.frac (451727919535) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7227646712560 : Int) * 68719476736 = (451727919535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F04AtanValue.hi))) = q11EdgeS001G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082F04.l.lo = N3.frac (1062104462731) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062104462731 : Int) * 549755813888 = (1062104462731 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.lo) = q11EdgeS001G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082F04.l.hi = N3.frac (2124208925495) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124208925495 : Int) * 1099511627776 = (2124208925495 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F04LogValue.hi) = q11EdgeS001G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082F04.a.lo = N3.frac (856357854397) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856357854397 : Int) * 549755813888 = (856357854397 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G011082F04AtanValue.lo = q11EdgeS001G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082F04.a.hi = N3.frac (428178927199) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428178927199 : Int) * 274877906944 = (428178927199 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G011082F04AtanValue.hi = q11EdgeS001G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082F04_exact : edge (q11EdgeS001G011082X + frequencyEdge 4) q11EdgeS001G011082Y = q11EdgeS001G011082F04 := by
  rw [q11EdgeS001G011082F04U_exact]
  exact q11EdgeS001G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
