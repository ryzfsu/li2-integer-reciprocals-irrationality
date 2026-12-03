/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082E0U : Rat := ((30079798693247522081 : Rat) / 12501340258005845000)
def q11EdgeS000G013082E0LogArgument : Rat := ((904882145013900984042416147446582570561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082E0AtanArgument : Rat := ((30079798693247522081 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082E0U_exact : q11EdgeS000G013082X = q11EdgeS000G013082E0U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082E0U = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30079798693247522081 : Int) * 12501340258005845000 = (30079798693247522081 : Int) * 12501340258005845000 := rfl
  have hBridge6 : q11EdgeS000G013082X = q11EdgeS000G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G013082E0LogArgument_exact : q11EdgeS000G013082E0U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082E0LogArgument := by
  have hBridge1 : q11EdgeS000G013082E0U = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30079798693247522081 : Int) * (30079798693247522081 : Int) * (156283508246437647231616054164025000000 : Int) = (904794289426295336986166147446582570561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082E0U * q11EdgeS000G013082E0U) = N3.frac (904794289426295336986166147446582570561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0U ^ 2) = (q11EdgeS000G013082E0U * q11EdgeS000G013082E0U) := pow_two q11EdgeS000G013082E0U
  have hBridge8 : (q11EdgeS000G013082E0U ^ 2) = N3.frac (904794289426295336986166147446582570561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((904794289426295336986166147446582570561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082E0U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082E0LogArgument = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 = (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082E0U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082E0AtanArgument_exact : q11EdgeS000G013082E0U / q11EdgeS000G013082Y = q11EdgeS000G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G013082E0U = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30079798693247522081 : Int) * 2500268051601169 * (296404432500000000 : Int) = (30079798693247522081 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082E0U / q11EdgeS000G013082Y) = N3.frac (30079798693247522081) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082E0AtanArgument = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30079798693247522081 : Int) * 296404432500000000 = (30079798693247522081 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082E0U / q11EdgeS000G013082Y) = q11EdgeS000G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082E0LogK : Int := 3
def q11EdgeS000G013082E0LogDown : Rat := ((795772096631 : Rat) / 1099511627776)
def q11EdgeS000G013082E0LogUp : Rat := ((99471512079 : Rat) / 137438953472)
def q11EdgeS000G013082E0LogY : Rat := ((-303739531145 : Rat) / 1895283724407)
theorem q11EdgeS000G013082E0LogK_exact : logRed q11EdgeS000G013082E0LogArgument = q11EdgeS000G013082E0LogK := by
  have hBridge1 : q11EdgeS000G013082E0LogArgument = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5756270388906411026732457919782887041 : Int) * 904882145013900984042416147446582570561 + (-33328828839573764064289808171228708787 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082E0LogArgument.num = (904882145013900984042416147446582570561 : Int) ∧ q11EdgeS000G013082E0LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (5756270388906411026732457919782887041) (-33328828839573764064289808171228708787) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 904882145013900984042416147446582570561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (904882145013900984042416147446582570561 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 904882145013900984042416147446582570561 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (904882145013900984042416147446582570561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082E0LogArgument / pow2z (3 : Int)) = N3.frac (904882145013900984042416147446582570561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (904882145013900984042416147446582570561 : Int) * 3 ≤ (4 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2286425828844301759284465290909052288317 rfl
  have hBridge42 : (q11EdgeS000G013082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt45 : (2 : Int) * 1250268065971501177852928433312200000000 ≤ (904882145013900984042416147446582570561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214110303098700596421391575715347711683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 904882145013900984042416147446582570561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G013082E0LogDown_exact : rdn (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK) = q11EdgeS000G013082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogArgument = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904882145013900984042416147446582570561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK) = N3.frac (904882145013900984042416147446582570561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250268065971501177852928433312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795772096631 : Int) * 1250268065971501177852928433312200000000 ≤ (904882145013900984042416147446582570561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745834917654296566935370374717287502336 rfl
  have hInt18 : (904882145013900984042416147446582570561 : Int) * 1099511627776 < ((795772096631 : Int)+1) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504433148317204610917558058594912497663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK)) = N3.frac (795772096631) 1099511627776 := root129_rdn_cert (795772096631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082E0LogDown = N3.frac (795772096631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795772096631 : Int) * 1099511627776 = (795772096631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK)) = q11EdgeS000G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082E0LogUp_exact : rup (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK) = q11EdgeS000G013082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogArgument = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904882145013900984042416147446582570561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (904882145013900984042416147446582570561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK) = N3.frac (904882145013900984042416147446582570561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250268065971501177852928433312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795772096632 : Int)-1) * 1250268065971501177852928433312200000000 < (904882145013900984042416147446582570561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745834917654296566935370374717287502335 rfl
  have hInt18 : (904882145013900984042416147446582570561 : Int) * 1099511627776 ≤ (795772096632 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504433148317204610917558058594912497664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK)) = N3.frac (795772096632) 1099511627776 := root129_rup_cert (795772096632 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082E0LogUp = N3.frac (99471512079) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795772096632 : Int) * 137438953472 = (99471512079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082E0LogArgument / pow2z q11EdgeS000G013082E0LogK)) = q11EdgeS000G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082E0LogY_exact : logCoordinate q11EdgeS000G013082E0LogDown = q11EdgeS000G013082E0LogY := by
  have hBridge1 : q11EdgeS000G013082E0LogDown = N3.frac (795772096631) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795772096631 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303739531145 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082E0LogDown - (1 : Rat)) = N3.frac (-303739531145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795772096631 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895283724407 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082E0LogDown + (1 : Rat)) = N3.frac (1895283724407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303739531145 : Int) * 1099511627776 * (1895283724407 : Int) = (-303739531145 : Int) * 1099511627776 * (1895283724407 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082E0LogDown - (1 : Rat)) / (q11EdgeS000G013082E0LogDown + (1 : Rat))) = N3.frac (-303739531145) (1895283724407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082E0LogDown = ((q11EdgeS000G013082E0LogDown - (1 : Rat)) / (q11EdgeS000G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082E0LogDown = N3.frac (-303739531145) (1895283724407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt23 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303739531145 : Int) * 1895283724407 = (-303739531145 : Int) * 1895283724407 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082E0LogDown = q11EdgeS000G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082E0LogH0 : Rat := ((15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716 : Rat) / 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391)
def q11EdgeS000G013082E0LogH1 : Rat := ((1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933 : Rat) / 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959)
def q11EdgeS000G013082E0LogH2 : Rat := ((1211907572388551873773668465837861091088913155734277697479601317380410550816 : Rat) / 5948190564216347624450679914392849080002428658757625331709771313502862680955)
def q11EdgeS000G013082E0LogH3 : Rat := ((48276640051058144901630838514163312475576797935837 : Rat) / 331181754877261027314859900215462069392634108126159)
def q11EdgeS000G013082E0LogH4 : Rat := ((1494200877075719267689532 : Rat) / 13171034785340920134172713)
def q11EdgeS000G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082E0LogP1 : Rat := ((92257702780184425011025 : Rat) / 3592100396002069127501649)
def q11EdgeS000G013082E0LogP2 : Rat := ((8511483722276848984104719358883691571371550625 : Rat) / 12903185254958221843436100008394626080232497719201)
def q11EdgeS000G013082E0LogP3 : Rat := ((785249935468195328929798158919199542498304330258716135298386970640625 : Rat) / 46349536864023487982732570761502720103915028509799677909426789455866462449)
def q11EdgeS000G013082E0LogP4 : Rat := ((72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625 : Rat) / 166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401)
def q11EdgeS000G013082E0LogP5 : Rat := ((6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625 : Rat) / 598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249)
def q11EdgeS000G013082E0LogP6 : Rat := ((616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625 : Rat) / 2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601)
theorem q11EdgeS000G013082E0LogH6_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 6 0 = q11EdgeS000G013082E0LogH6 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082E0LogH5_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 5 1 = q11EdgeS000G013082E0LogH5 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592100396002069127501649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH6)) = q11EdgeS000G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 5 0 q11EdgeS000G013082E0LogH6 q11EdgeS000G013082E0LogH5 q11EdgeS000G013082E0LogH6_exact hBridge32
theorem q11EdgeS000G013082E0LogH4_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 4 2 = q11EdgeS000G013082E0LogH4 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH4 = N3.frac (1494200877075719267689532) (13171034785340920134172713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39513104356022760402518139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (1 : Int) * (39513104356022760402518139 : Int) = (92257702780184425011025 : Int) * 3592100396002069127501649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH5) = N3.frac (92257702780184425011025) (39513104356022760402518139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39513104356022760402518139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13171034785340920134172713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39513104356022760402518139 + (92257702780184425011025 : Int) * 9) * (13171034785340920134172713 : Int) = (1494200877075719267689532 : Int) * 9 * 39513104356022760402518139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH5)) = N3.frac (1494200877075719267689532) (13171034785340920134172713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13171034785340920134172713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13171034785340920134172713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494200877075719267689532 : Int) * 13171034785340920134172713 = (1494200877075719267689532 : Int) * 13171034785340920134172713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH5)) = q11EdgeS000G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 4 1 q11EdgeS000G013082E0LogH5 q11EdgeS000G013082E0LogH4 q11EdgeS000G013082E0LogH5_exact hBridge32
theorem q11EdgeS000G013082E0LogH3_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 3 3 = q11EdgeS000G013082E0LogH3 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH3 = N3.frac (48276640051058144901630838514163312475576797935837) (331181754877261027314859900215462069392634108126159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH4 = N3.frac (1494200877075719267689532) (13171034785340920134172713) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13171034785340920134172713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47311679268180146759265700030780295627519158303737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (1494200877075719267689532 : Int) * (47311679268180146759265700030780295627519158303737 : Int) = (137851540411142591766448354769002406865377090300 : Int) * 3592100396002069127501649 * 13171034785340920134172713 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH4) = N3.frac (137851540411142591766448354769002406865377090300) (47311679268180146759265700030780295627519158303737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47311679268180146759265700030780295627519158303737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331181754877261027314859900215462069392634108126159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47311679268180146759265700030780295627519158303737 + (137851540411142591766448354769002406865377090300 : Int) * 7) * (331181754877261027314859900215462069392634108126159 : Int) = (48276640051058144901630838514163312475576797935837 : Int) * 7 * 47311679268180146759265700030780295627519158303737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH4)) = N3.frac (48276640051058144901630838514163312475576797935837) (331181754877261027314859900215462069392634108126159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331181754877261027314859900215462069392634108126159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331181754877261027314859900215462069392634108126159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48276640051058144901630838514163312475576797935837 : Int) * 331181754877261027314859900215462069392634108126159 = (48276640051058144901630838514163312475576797935837 : Int) * 331181754877261027314859900215462069392634108126159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH4)) = q11EdgeS000G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 3 2 q11EdgeS000G013082E0LogH4 q11EdgeS000G013082E0LogH3 q11EdgeS000G013082E0LogH4_exact hBridge32
theorem q11EdgeS000G013082E0LogH2_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 2 4 = q11EdgeS000G013082E0LogH2 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH2 = N3.frac (1211907572388551873773668465837861091088913155734277697479601317380410550816) (5948190564216347624450679914392849080002428658757625331709771313502862680955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH3 = N3.frac (48276640051058144901630838514163312475576797935837) (331181754877261027314859900215462069392634108126159) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (331181754877261027314859900215462069392634108126159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1189638112843269524890135982878569816000485731751525066341954262700572536191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (48276640051058144901630838514163312475576797935837 : Int) * (1189638112843269524890135982878569816000485731751525066341954262700572536191 : Int) = (4453891909056469776706496591858255017685484796550526227529410935967602925 : Int) * 3592100396002069127501649 * 331181754877261027314859900215462069392634108126159 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH3) = N3.frac (4453891909056469776706496591858255017685484796550526227529410935967602925) (1189638112843269524890135982878569816000485731751525066341954262700572536191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1189638112843269524890135982878569816000485731751525066341954262700572536191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5948190564216347624450679914392849080002428658757625331709771313502862680955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1189638112843269524890135982878569816000485731751525066341954262700572536191 + (4453891909056469776706496591858255017685484796550526227529410935967602925 : Int) * 5) * (5948190564216347624450679914392849080002428658757625331709771313502862680955 : Int) = (1211907572388551873773668465837861091088913155734277697479601317380410550816 : Int) * 5 * 1189638112843269524890135982878569816000485731751525066341954262700572536191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH3)) = N3.frac (1211907572388551873773668465837861091088913155734277697479601317380410550816) (5948190564216347624450679914392849080002428658757625331709771313502862680955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5948190564216347624450679914392849080002428658757625331709771313502862680955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5948190564216347624450679914392849080002428658757625331709771313502862680955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1211907572388551873773668465837861091088913155734277697479601317380410550816 : Int) * 5948190564216347624450679914392849080002428658757625331709771313502862680955 = (1211907572388551873773668465837861091088913155734277697479601317380410550816 : Int) * 5948190564216347624450679914392849080002428658757625331709771313502862680955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH3)) = q11EdgeS000G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 2 3 q11EdgeS000G013082E0LogH3 q11EdgeS000G013082E0LogH2 q11EdgeS000G013082E0LogH3_exact hBridge32
theorem q11EdgeS000G013082E0LogH1_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 1 5 = q11EdgeS000G013082E0LogH1 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH1 = N3.frac (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933) (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH2 = N3.frac (1211907572388551873773668465837861091088913155734277697479601317380410550816) (5948190564216347624450679914392849080002428658757625331709771313502862680955) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5948190564216347624450679914392849080002428658757625331709771313502862680955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (1211907572388551873773668465837861091088913155734277697479601317380410550816 : Int) * (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) = (22361561722095571902524444395286493085554859768510267162011475031621290375845820241686653424549280 : Int) * 3592100396002069127501649 * 5948190564216347624450679914392849080002428658757625331709771313502862680955 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH2) = N3.frac (22361561722095571902524444395286493085554859768510267162011475031621290375845820241686653424549280) (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 + (22361561722095571902524444395286493085554859768510267162011475031621290375845820241686653424549280 : Int) * 3) * (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) = (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933 : Int) * 3 * 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH2)) = N3.frac (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933) (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933 : Int) * 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 = (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933 : Int) * 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH2)) = q11EdgeS000G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 1 4 q11EdgeS000G013082E0LogH2 q11EdgeS000G013082E0LogH1 q11EdgeS000G013082E0LogH2_exact hBridge32
theorem q11EdgeS000G013082E0LogH0_exact : hsum (q11EdgeS000G013082E0LogY ^ 2) 0 6 = q11EdgeS000G013082E0LogH0 := by
  have hBridge1 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt2 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge6 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge8 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E0LogH0 = N3.frac (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716) (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E0LogH1 = N3.frac (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933) (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959) := rfl
  have hInt19 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92257702780184425011025 : Int) * (1446794740469916458312152159729920000504371308241752357521468036069614744869682251280210249246108933 : Int) * (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) = (133477959150207615278354870771003092094659406303642740070663074392882053005518998768641005382237836607798465377906875986325 : Int) * 3592100396002069127501649 * 4273299536243462659228883146003900522256449345419726271078369683113980363481509293115570787464678959 := rfl
  have hBridge23 : ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH1) = N3.frac (133477959150207615278354870771003092094659406303642740070663074392882053005518998768641005382237836607798465377906875986325) (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 + (133477959150207615278354870771003092094659406303642740070663074392882053005518998768641005382237836607798465377906875986325 : Int) * 1) * (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) = (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716 : Int) * 1 * 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH1)) = N3.frac (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716) (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716 : Int) * 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 = (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716 : Int) * 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082E0LogY ^ 2) * q11EdgeS000G013082E0LogH1)) = q11EdgeS000G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 0 5 q11EdgeS000G013082E0LogH1 q11EdgeS000G013082E0LogH0 q11EdgeS000G013082E0LogH1_exact hBridge32
theorem q11EdgeS000G013082E0LogP0_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082E0LogP0 := by
  have hBridge1 : q11EdgeS000G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082E0LogP1_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082E0LogP1 := by
  have hBridge1 : q11EdgeS000G013082E0LogP1 = N3.frac (92257702780184425011025) (3592100396002069127501649) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92257702780184425011025 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP0 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92257702780184425011025 : Int) * 3592100396002069127501649 = (92257702780184425011025 : Int) * 3592100396002069127501649 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP0 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 0 q11EdgeS000G013082E0LogP0 q11EdgeS000G013082E0LogP1 q11EdgeS000G013082E0LogP0_exact hBridge19
theorem q11EdgeS000G013082E0LogP2_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082E0LogP2 := by
  have hBridge1 : q11EdgeS000G013082E0LogP2 = N3.frac (8511483722276848984104719358883691571371550625) (12903185254958221843436100008394626080232497719201) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP1 = N3.frac (92257702780184425011025) (3592100396002069127501649) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12903185254958221843436100008394626080232497719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92257702780184425011025 : Int) * (92257702780184425011025 : Int) * (12903185254958221843436100008394626080232497719201 : Int) = (8511483722276848984104719358883691571371550625 : Int) * 3592100396002069127501649 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP1 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (8511483722276848984104719358883691571371550625) (12903185254958221843436100008394626080232497719201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12903185254958221843436100008394626080232497719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12903185254958221843436100008394626080232497719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8511483722276848984104719358883691571371550625 : Int) * 12903185254958221843436100008394626080232497719201 = (8511483722276848984104719358883691571371550625 : Int) * 12903185254958221843436100008394626080232497719201 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP1 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 1 q11EdgeS000G013082E0LogP1 q11EdgeS000G013082E0LogP2 q11EdgeS000G013082E0LogP1_exact hBridge19
theorem q11EdgeS000G013082E0LogP3_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082E0LogP3 := by
  have hBridge1 : q11EdgeS000G013082E0LogP3 = N3.frac (785249935468195328929798158919199542498304330258716135298386970640625) (46349536864023487982732570761502720103915028509799677909426789455866462449) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP2 = N3.frac (8511483722276848984104719358883691571371550625) (12903185254958221843436100008394626080232497719201) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (12903185254958221843436100008394626080232497719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46349536864023487982732570761502720103915028509799677909426789455866462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8511483722276848984104719358883691571371550625 : Int) * (92257702780184425011025 : Int) * (46349536864023487982732570761502720103915028509799677909426789455866462449 : Int) = (785249935468195328929798158919199542498304330258716135298386970640625 : Int) * 12903185254958221843436100008394626080232497719201 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP2 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (785249935468195328929798158919199542498304330258716135298386970640625) (46349536864023487982732570761502720103915028509799677909426789455866462449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46349536864023487982732570761502720103915028509799677909426789455866462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46349536864023487982732570761502720103915028509799677909426789455866462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785249935468195328929798158919199542498304330258716135298386970640625 : Int) * 46349536864023487982732570761502720103915028509799677909426789455866462449 = (785249935468195328929798158919199542498304330258716135298386970640625 : Int) * 46349536864023487982732570761502720103915028509799677909426789455866462449 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP2 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 2 q11EdgeS000G013082E0LogP2 q11EdgeS000G013082E0LogP3 q11EdgeS000G013082E0LogP2_exact hBridge19
theorem q11EdgeS000G013082E0LogP4_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082E0LogP4 := by
  have hBridge1 : q11EdgeS000G013082E0LogP4 = N3.frac (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625) (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP3 = N3.frac (785249935468195328929798158919199542498304330258716135298386970640625) (46349536864023487982732570761502720103915028509799677909426789455866462449) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (46349536864023487982732570761502720103915028509799677909426789455866462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785249935468195328929798158919199542498304330258716135298386970640625 : Int) * (92257702780184425011025 : Int) * (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 : Int) = (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625 : Int) * 46349536864023487982732570761502720103915028509799677909426789455866462449 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP3 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625) (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625 : Int) * 166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 = (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625 : Int) * 166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP3 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 3 q11EdgeS000G013082E0LogP3 q11EdgeS000G013082E0LogP4 q11EdgeS000G013082E0LogP3_exact hBridge19
theorem q11EdgeS000G013082E0LogP5_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082E0LogP5 := by
  have hBridge1 : q11EdgeS000G013082E0LogP5 = N3.frac (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625) (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP4 = N3.frac (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625) (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72445355154583764527395756493033448954230237632705018446900620715142117852162613616937890625 : Int) * (92257702780184425011025 : Int) * (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 : Int) = (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625 : Int) * 166492189723771272437488953740411708659342182289080244327728688952492741434344517913593667044078401 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP4 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625) (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625 : Int) * 598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 = (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625 : Int) * 598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP4 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 4 q11EdgeS000G013082E0LogP4 q11EdgeS000G013082E0LogP5 q11EdgeS000G013082E0LogP4_exact hBridge19
theorem q11EdgeS000G013082E0LogP6_exact : (q11EdgeS000G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082E0LogP6 := by
  have hBridge1 : q11EdgeS000G013082E0LogP6 = N3.frac (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625) (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601) := rfl
  have hBridge2 : q11EdgeS000G013082E0LogP5 = N3.frac (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625) (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249) := rfl
  have hBridge3 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hInt4 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge8 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge10 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge9.trans hBridge8
  have hInt11 : (598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6683642043656490637805079021319786040523440996365948085584374671062735029617019815768763626337795023105255869140625 : Int) * (92257702780184425011025 : Int) * (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 : Int) = (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625 : Int) * 598056660638010411904695174140923479131639615112536304074274581508649917459181524330783757389240667077493058288620812783249 * 3592100396002069127501649 := rfl
  have hBridge15 : (q11EdgeS000G013082E0LogP5 * (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625) (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625 : Int) * 2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 = (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625 : Int) * 2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 := rfl
  have hBridge19 : (q11EdgeS000G013082E0LogP5 * (q11EdgeS000G013082E0LogY ^ 2)) = q11EdgeS000G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0LogY ^ 2) 5 q11EdgeS000G013082E0LogP5 q11EdgeS000G013082E0LogP6 q11EdgeS000G013082E0LogP5_exact hBridge19
def q11EdgeS000G013082E0LogPositive : QI := ⟨((965444321337 : Rat) / 549755813888), ((482722160721 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082E0LogPositive_exact : logPos q11EdgeS000G013082E0LogArgument q11EdgeS000G013082E0LogK = q11EdgeS000G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082E0LogArgument q11EdgeS000G013082E0LogK q11EdgeS000G013082E0LogDown q11EdgeS000G013082E0LogUp q11EdgeS000G013082E0LogY q11EdgeS000G013082E0LogH0 q11EdgeS000G013082E0LogP6 q11EdgeS000G013082E0LogPositive
    q11EdgeS000G013082E0LogDown_exact q11EdgeS000G013082E0LogUp_exact q11EdgeS000G013082E0LogY_exact q11EdgeS000G013082E0LogH0_exact q11EdgeS000G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0LogDown = N3.frac (795772096631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082E0LogUp = N3.frac (99471512079) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G013082E0LogY = N3.frac (-303739531145) (1895283724407) := rfl
  have hBridge7 : q11EdgeS000G013082E0LogH0 = N3.frac (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716) (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391) := rfl
  have hBridge8 : q11EdgeS000G013082E0LogP6 = N3.frac (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625) (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795772096631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795772096630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895283724407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895283724406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303739531145 : Int) * 1 < (0 : Int) * 1895283724407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303739531144 rfl
  have hBridge16 : q11EdgeS000G013082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082E0LogY) = N3.frac (303739531145) (1895283724407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303739531145) (1895283724407))
  have hInt18 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303739531145 : Int) * (15483598915525808187498864340388039056473409527525407877977043999781563267791178123258757445039414958263453628119174404089716 : Int) * (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) = (-4702981075039039440018107304969422670379181587050143360931636715566687509374046522925796005871550005468041148393367221682695108356204820 : Int) * 1895283724407 * 15350120956375600572220509469617035964378750121221765137906380925388681214785659124490116439657177121655655162741267528103391 := rfl
  have hBridge22 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0) = N3.frac (-4702981075039039440018107304969422670379181587050143360931636715566687509374046522925796005871550005468041148393367221682695108356204820) (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4702981075039039440018107304969422670379181587050143360931636715566687509374046522925796005871550005468041148393367221682695108356204820 : Int) * (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) = (-9405962150078078880036214609938845340758363174100286721863273431133375018748093045851592011743100010936082296786734443365390216712409640 : Int) * 1 * 29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) = N3.frac (-9405962150078078880036214609938845340758363174100286721863273431133375018748093045851592011743100010936082296786734443365390216712409640) (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4071599299776811790746829013015557916106060852070872414076678924489605935310220228011775207425192138283818658885903839706340369983471570075498790319029786707607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303739531145 : Int) * (616617461152804928438062113740524114840112552816170875295278967975684551038579987048868724427798070822845895458536732216839205722900390625 : Int) * (4071599299776811790746829013015557916106060852070872414076678924489605935310220228011775207425192138283818658885903839706340369983471570075498790319029786707607 : Int) = (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 1895283724407 * 2148279567509472268739049119612850600527623513563254576894384975836784661875062285201487256241634260450955845850109147270525469380524107765527077601 := rfl
  have hBridge32 : ((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) = N3.frac (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625) (4071599299776811790746829013015557916106060852070872414076678924489605935310220228011775207425192138283818658885903839706340369983471570075498790319029786707607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895283724407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303739531145 : Int) * (-303739531145 : Int) * (3592100396002069127501649 : Int) = (92257702780184425011025 : Int) * 1895283724407 * 1895283724407 := rfl
  have hBridge37 : (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) = N3.frac (92257702780184425011025) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082E0LogY ^ 2) = (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogY) := pow_two q11EdgeS000G013082E0LogY
  have hBridge39 : (q11EdgeS000G013082E0LogY ^ 2) = N3.frac (92257702780184425011025) (3592100396002069127501649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592100396002069127501649 - (92257702780184425011025 : Int) * 1) * (3592100396002069127501649 : Int) = (3499842693221884702490624 : Int) * 1 * 3592100396002069127501649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2)) = N3.frac (3499842693221884702490624) (3592100396002069127501649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4071599299776811790746829013015557916106060852070872414076678924489605935310220228011775207425192138283818658885903839706340369983471570075498790319029786707607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592100396002069127501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3967026387934789947495248752250007225323483601034824851231554518759173694942774501272435123176936426911135505372362398080593197763871954725334104334350818476032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3499842693221884702490624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 3592100396002069127501649 * (3967026387934789947495248752250007225323483601034824851231554518759173694942774501272435123176936426911135505372362398080593197763871954725334104334350818476032 : Int) = (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 4071599299776811790746829013015557916106060852070872414076678924489605935310220228011775207425192138283818658885903839706340369983471570075498790319029786707607 * (3499842693221884702490624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))) = N3.frac (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625) (3967026387934789947495248752250007225323483601034824851231554518759173694942774501272435123176936426911135505372362398080593197763871954725334104334350818476032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3967026387934789947495248752250007225323483601034824851231554518759173694942774501272435123176936426911135505372362398080593197763871954725334104334350818476032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * (1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 : Int) = (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 1 * 3967026387934789947495248752250007225323483601034824851231554518759173694942774501272435123176936426911135505372362398080593197763871954725334104334350818476032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2)))) = N3.frac (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625) (1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G013082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G013082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99471512079 : Int) * 1099511627776 - (795772096631 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795772096631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795772096631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795772096631 : Int) = (1 : Int) * 1099511627776 * (795772096631 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) / q11EdgeS000G013082E0LogDown) = N3.frac (1) (795772096631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9405962150078078880036214609938845340758363174100286721863273431133375018748093045851592011743100010936082296786734443365390216712409640 : Int) * 1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 - (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137) * (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) = (-49379081869929973879691508744122838761820153866203951988331807321309431357348236772111645754298238007230162934769796154638531425039203543950968582260518541526165 : Int) * 29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 * 1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) = N3.frac (-49379081869929973879691508744122838761820153866203951988331807321309431357348236772111645754298238007230162934769796154638531425039203543950968582260518541526165) (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49379081869929973879691508744122838761820153866203951988331807321309431357348236772111645754298238007230162934769796154638531425039203543950968582260518541526165 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) * (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Int) = (127894924949894370892955306268259078543154899547681503149965493654241552426497203105176107566329118227282829331179879865365482490809971166344704181601755441055934192845202642791 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogK : Rat) * L2.lo)) = N3.frac (127894924949894370892955306268259078543154899547681503149965493654241552426497203105176107566329118227282829331179879865365482490809971166344704181601755441055934192845202642791) (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9405962150078078880036214609938845340758363174100286721863273431133375018748093045851592011743100010936082296786734443365390216712409640 : Int) * 1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 + (187291098546373220165422263599934456828101923431412791036392297164913895292878108072803558560353594436466716641163631831303156820127965437974853515625 : Int) * 29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137) * (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) = (-49379081841087144703550032838647810167430247514676255779894237501705017593951496897008417111086489988935709391553921791899332123018517393651261904812391100119915 : Int) * 29092834416297489024499487569646788130543822513716789759761837614761122916841001141675970750614553329399602251013947220379765435446164137 * 1983513193967394973747624376125003612661741800517412425615777259379586847471387250636217561588468213455567752686181199040296598881935977362667052167175409238016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) = N3.frac (-49379081841087144703550032838647810167430247514676255779894237501705017593951496897008417111086489988935709391553921791899332123018517393651261904812391100119915) (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795772096631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49379081841087144703550032838647810167430247514676255779894237501705017593951496897008417111086489988935709391553921791899332123018517393651261904812391100119915 : Int) * 795772096631 + (1 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) * (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) = (-49379081840895217245195947516765476611901966205555549174237289600125316157580150972226232313592120262979190359052541889972656329889965154682339064537862234504043 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 * 795772096631 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) / q11EdgeS000G013082E0LogDown)) = N3.frac (-49379081840895217245195947516765476611901966205555549174237289600125316157580150972226232313592120262979190359052541889972656329889965154682339064537862234504043) (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49379081840895217245195947516765476611901966205555549174237289600125316157580150972226232313592120262979190359052541889972656329889965154682339064537862234504043 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232) * (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Int) = (127894924963739221735885982144477793442625175851703948184287936699430283367356678406347457092959523748269357171052330895130664626401357125134023235282358238465420052263412443289 : Int) * 152730515935489412978567076961625278174954118639840756772414848972228187255296818298988752242312052436078716956835952326102838113909070256925363016872506511327232 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) / q11EdgeS000G013082E0LogDown)) + ((q11EdgeS000G013082E0LogK : Rat) * L2.hi)) = N3.frac (127894924963739221735885982144477793442625175851703948184287936699430283367356678406347457092959523748269357171052330895130664626401357125134023235282358238465420052263412443289) (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930888642674 : Int) * 72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 ≤ (127894924949894370892955306268259078543154899547681503149965493654241552426497203105176107566329118227282829331179879865365482490809971166344704181601755441055934192845202642791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22460171307557925649706771424031513774751341664030133273569799312487619605826792808991555924133088064276646567021501901730428029813764900232114104784128255565450567709481762816 rfl
  have hInt115 : (127894924949894370892955306268259078543154899547681503149965493654241552426497203105176107566329118227282829331179879865365482490809971166344704181601755441055934192845202642791 : Int) * 1099511627776 < ((1930888642674 : Int)+1) * 72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50367413882017943423477755477988596438983341677873914107075403787825656329964613011372801186039208667709741142041051659529241328396355423390285710237628160434549432290518237183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogK : Rat) * L2.lo))) = N3.frac (1930888642674) 1099511627776 := root129_rdn_cert (1930888642674 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930888642884 : Int)-1) * 72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 < (127894924963739221735885982144477793442625175851703948184287936699430283367356678406347457092959523748269357171052330895130664626401357125134023235282358238465420052263412443289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24069353312834424339234955813256178268402119333441772583234233263110625889601333872885154612997625663621323328910644551660252116213264218122058541839990623735608649141677195263 rfl
  have hInt119 : (127894924963739221735885982144477793442625175851703948184287936699430283367356678406347457092959523748269357171052330895130664626401357125134023235282358238465420052263412443289 : Int) * 1099511627776 ≤ (1930888642884 : Int) * 72827585189575869073184526902020110213734683341904047380645203100313275935791405820364357110172296731986387709062553561259669358210120323622399815021756416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48758231876741444733949571088763931945332564008462274797410969837202650046190071947479202497174671068365064380151909009599417241996856105500341273181765792264391350858322804736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) / q11EdgeS000G013082E0LogDown)) + ((q11EdgeS000G013082E0LogK : Rat) * L2.hi))) = N3.frac (1930888642884) 1099511627776 := root129_rup_cert (1930888642884 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082E0LogPositive.lo = N3.frac (965444321337) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G013082E0LogPositive.hi = N3.frac (482722160721) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930888642674 : Int) * 549755813888 = (965444321337 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogK : Rat) * L2.lo))) = q11EdgeS000G013082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930888642884 : Int) * 274877906944 = (482722160721 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082E0LogY * q11EdgeS000G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082E0LogY) * q11EdgeS000G013082E0LogP6) / ((1 : Rat) - (q11EdgeS000G013082E0LogY ^ 2))))) + ((q11EdgeS000G013082E0LogUp - q11EdgeS000G013082E0LogDown) / q11EdgeS000G013082E0LogDown)) + ((q11EdgeS000G013082E0LogK : Rat) * L2.hi))) = q11EdgeS000G013082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082E0LogValue : QI := ⟨((965444321337 : Rat) / 549755813888), ((482722160721 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082E0LogValue_exact : logI q11EdgeS000G013082E0LogArgument = q11EdgeS000G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082E0LogArgument q11EdgeS000G013082E0LogK q11EdgeS000G013082E0LogPositive q11EdgeS000G013082E0LogValue q11EdgeS000G013082E0LogK_exact q11EdgeS000G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0LogArgument = N3.frac (904882145013900984042416147446582570561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (904882145013900984042416147446582570561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904882145013900984042416147446582570560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082E0LogPositive.lo = N3.frac (965444321337) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G013082E0LogPositive.hi = N3.frac (482722160721) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G013082E0LogValue.lo = N3.frac (965444321337) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G013082E0LogValue.hi = N3.frac (482722160721) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965444321337 : Int) * 549755813888 = (965444321337 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G013082E0LogPositive.lo = q11EdgeS000G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482722160721 : Int) * 274877906944 = (482722160721 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G013082E0LogPositive.hi = q11EdgeS000G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082E0AtanMagnitude : Rat := ((30079798693247522081 : Rat) / 296404432500000000)
def q11EdgeS000G013082E0AtanReduced : Rat := ((296404432500000000 : Rat) / 30079798693247522081)
def q11EdgeS000G013082E0AtanRatio : Rat := ((296404432500000000 : Rat) / 30079798693247522081)
def q11EdgeS000G013082E0AtanDown : Rat := ((10834517989 : Rat) / 1099511627776)
def q11EdgeS000G013082E0AtanUp : Rat := ((5417258995 : Rat) / 549755813888)
def q11EdgeS000G013082E0AtanIndex : Nat := 0
theorem q11EdgeS000G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082E0AtanArgument = q11EdgeS000G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082E0AtanArgument = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (30079798693247522081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30079798693247522081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082E0AtanMagnitude = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30079798693247522081 : Int) * 296404432500000000 = (30079798693247522081 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082E0AtanArgument = q11EdgeS000G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082E0AtanMagnitude = q11EdgeS000G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G013082E0AtanMagnitude = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (30079798693247522081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29783394260747522080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (30079798693247522081 : Int) = (296404432500000000 : Int) * 1 * (30079798693247522081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082E0AtanMagnitude) = N3.frac (296404432500000000) (30079798693247522081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082E0AtanReduced = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hInt14 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 30079798693247522081 = (296404432500000000 : Int) * 30079798693247522081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082E0AtanMagnitude) = q11EdgeS000G013082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082E0AtanIndex_exact : atIdx q11EdgeS000G013082E0AtanReduced = q11EdgeS000G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G013082E0AtanReduced = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30079798693247522081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30079798693247522080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 30079798693247522081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27708563233247522080 rfl
  have hBridge13 : q11EdgeS000G013082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082E0AtanIndex]
theorem q11EdgeS000G013082E0AtanRatio_exact : (q11EdgeS000G013082E0AtanReduced - (q11EdgeS000G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082E0AtanReduced * ((q11EdgeS000G013082E0AtanIndex : Rat) / 4)) = q11EdgeS000G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G013082E0AtanReduced = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 30079798693247522081) * (30079798693247522081 : Int) = (296404432500000000 : Int) * 30079798693247522081 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082E0AtanReduced - ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (30079798693247522081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30079798693247522081 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082E0AtanReduced * ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082E0AtanReduced * ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (30079798693247522081 : Int) = (296404432500000000 : Int) * 30079798693247522081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082E0AtanReduced - ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082E0AtanReduced * ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (30079798693247522081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082E0AtanRatio = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hInt35 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30079798693247522081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 30079798693247522081 = (296404432500000000 : Int) * 30079798693247522081 := rfl
  have hBridge38 : ((q11EdgeS000G013082E0AtanReduced - ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082E0AtanReduced * ((q11EdgeS000G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082E0AtanDown_exact : rdn q11EdgeS000G013082E0AtanRatio = q11EdgeS000G013082E0AtanDown := by
  have hBridge1 : q11EdgeS000G013082E0AtanRatio = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hInt2 : 0 < (30079798693247522081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10834517989 : Int) * 30079798693247522081 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10607546303730784891 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((10834517989 : Int)+1) * 30079798693247522081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19472252389516737189 rfl
  have hBridge5 : (rdn q11EdgeS000G013082E0AtanRatio) = N3.frac (10834517989) 1099511627776 := root129_rdn_cert (10834517989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10834517989 : Int) * 1099511627776 = (10834517989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082E0AtanRatio) = q11EdgeS000G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082E0AtanUp_exact : rup q11EdgeS000G013082E0AtanRatio = q11EdgeS000G013082E0AtanUp := by
  have hBridge1 : q11EdgeS000G013082E0AtanRatio = N3.frac (296404432500000000) (30079798693247522081) := rfl
  have hInt2 : 0 < (30079798693247522081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10834517990 : Int)-1) * 30079798693247522081 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10607546303730784890 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (10834517990 : Int) * 30079798693247522081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19472252389516737190 rfl
  have hBridge5 : (rup q11EdgeS000G013082E0AtanRatio) = N3.frac (10834517990) 1099511627776 := root129_rup_cert (10834517990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082E0AtanUp = N3.frac (5417258995) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10834517990 : Int) * 549755813888 = (5417258995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082E0AtanRatio) = q11EdgeS000G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082E0AtanH0 : Rat := ((8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G013082E0AtanH1 : Rat := ((2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G013082E0AtanH2 : Rat := ((1224340099623696227598685463442718326735038623275073838033860014225047419693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G013082E0AtanH3 : Rat := ((144677735746862498257800660675228350484377384411215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G013082E0AtanH4 : Rat := ((13297127534740435240330847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082E0AtanP1 : Rat := ((117386780053964604121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082E0AtanP2 : Rat := ((13779656131437862226390019257936250182641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082E0AtanP3 : Rat := ((1617549463520361104896109962384802922414734814541435511263561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082E0AtanP4 : Rat := ((189878923100673070986008801058957864949835635207631332888808078639969305857734881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082E0AtanP5 : Rat := ((22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082E0AtanP6 : Rat := ((2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082E0AtanH6_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 6 0 = q11EdgeS000G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082E0AtanH5_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 5 1 = q11EdgeS000G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-117386780053964604121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH6)) = q11EdgeS000G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 5 0 q11EdgeS000G013082E0AtanH6 q11EdgeS000G013082E0AtanH5 q11EdgeS000G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b4da0c5885e79d6 : q11EdgeS000G013082E0AtanH4 = N3.frac (13297127534740435240330847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanH4_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 4 2 = q11EdgeS000G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH4 = N3.frac (13297127534740435240330847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4da0c5885e79d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-117386780053964604121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-117386780053964604121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH5) = N3.frac (-117386780053964604121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-117386780053964604121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297127534740435240330847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH5)) = N3.frac (13297127534740435240330847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297127534740435240330847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297127534740435240330847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH5)) = q11EdgeS000G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 4 1 q11EdgeS000G013082E0AtanH5 q11EdgeS000G013082E0AtanH4 q11EdgeS000G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bcc828801fbecffd : q11EdgeS000G013082E0AtanH3 = N3.frac (144677735746862498257800660675228350484377384411215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanH3_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 3 3 = q11EdgeS000G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH3 = N3.frac (144677735746862498257800660675228350484377384411215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcc828801fbecffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH4 = N3.frac (13297127534740435240330847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4da0c5885e79d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-117386780053964604121 : Int) * (13297127534740435240330847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1560906985270092052019680526238351651419620487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH4) = N3.frac (-1560906985270092052019680526238351651419620487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1560906985270092052019680526238351651419620487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677735746862498257800660675228350484377384411215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH4)) = N3.frac (144677735746862498257800660675228350484377384411215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677735746862498257800660675228350484377384411215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677735746862498257800660675228350484377384411215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH4)) = q11EdgeS000G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 3 2 q11EdgeS000G013082E0AtanH4 q11EdgeS000G013082E0AtanH3 q11EdgeS000G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3601fac94e254baa : q11EdgeS000G013082E0AtanH2 = N3.frac (1224340099623696227598685463442718326735038623275073838033860014225047419693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanH2_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 2 4 = q11EdgeS000G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH2 = N3.frac (1224340099623696227598685463442718326735038623275073838033860014225047419693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3601fac94e254baa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH3 = N3.frac (144677735746862498257800660675228350484377384411215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcc828801fbecffd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-117386780053964604121 : Int) * (144677735746862498257800660675228350484377384411215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-16983253544822560507940914424840946681543451946019988882616654147617015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH3) = N3.frac (-16983253544822560507940914424840946681543451946019988882616654147617015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-16983253544822560507940914424840946681543451946019988882616654147617015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224340099623696227598685463442718326735038623275073838033860014225047419693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH3)) = N3.frac (1224340099623696227598685463442718326735038623275073838033860014225047419693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224340099623696227598685463442718326735038623275073838033860014225047419693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224340099623696227598685463442718326735038623275073838033860014225047419693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH3)) = q11EdgeS000G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 2 3 q11EdgeS000G013082E0AtanH3 q11EdgeS000G013082E0AtanH2 q11EdgeS000G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cad07528832c6bea : q11EdgeS000G013082E0AtanH1 = N3.frac (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanH1_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 1 5 = q11EdgeS000G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH1 = N3.frac (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cad07528832c6bea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH2 = N3.frac (1224340099623696227598685463442718326735038623275073838033860014225047419693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3601fac94e254baa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117386780053964604121 : Int) * (1224340099623696227598685463442718326735038623275073838033860014225047419693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-143721341985775940641615286779472594317097809424261861873720574197173840606255971146185284354853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH2) = N3.frac (-143721341985775940641615286779472594317097809424261861873720574197173840606255971146185284354853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-143721341985775940641615286779472594317097809424261861873720574197173840606255971146185284354853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH2)) = N3.frac (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH2)) = q11EdgeS000G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 1 4 q11EdgeS000G013082E0AtanH2 q11EdgeS000G013082E0AtanH1 q11EdgeS000G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7838edbe54645ab : q11EdgeS000G013082E0AtanH0 = N3.frac (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanH0_exact : hsum (-q11EdgeS000G013082E0AtanDown ^ 2) 0 6 = q11EdgeS000G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge8 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (-117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E0AtanH0 = N3.frac (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7838edbe54645ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E0AtanH1 = N3.frac (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cad07528832c6bea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117386780053964604121 : Int) * (2466921305146665369225608455339053219771806625512509687426959336460466609436033579305375025127390427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-289583948657690907060805706606545522345367030387515316428604725713204084274067519791687286071800673426795111986860149667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH1) = N3.frac (-289583948657690907060805706606545522345367030387515316428604725713204084274067519791687286071800673426795111986860149667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-289583948657690907060805706606545522345367030387515316428604725713204084274067519791687286071800673426795111986860149667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH1)) = N3.frac (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082E0AtanDown ^ 2)) * q11EdgeS000G013082E0AtanH1)) = q11EdgeS000G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E0AtanDown ^ 2) 0 5 q11EdgeS000G013082E0AtanH1 q11EdgeS000G013082E0AtanH0 q11EdgeS000G013082E0AtanH1_exact hBridge33
theorem q11EdgeS000G013082E0AtanP0_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a14bf39b3d3b0f7c : q11EdgeS000G013082E0AtanP1 = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP1_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP1 = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14bf39b3d3b0f7c
  have hBridge2 : q11EdgeS000G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP0 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117386780053964604121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (117386780053964604121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP0 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 0 q11EdgeS000G013082E0AtanP0 q11EdgeS000G013082E0AtanP1 q11EdgeS000G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8218ca26020586d : q11EdgeS000G013082E0AtanP2 = N3.frac (13779656131437862226390019257936250182641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP2_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP2 = N3.frac (13779656131437862226390019257936250182641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8218ca26020586d
  have hBridge2 : q11EdgeS000G013082E0AtanP1 = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14bf39b3d3b0f7c
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117386780053964604121 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13779656131437862226390019257936250182641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP1 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (13779656131437862226390019257936250182641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13779656131437862226390019257936250182641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13779656131437862226390019257936250182641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP1 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 1 q11EdgeS000G013082E0AtanP1 q11EdgeS000G013082E0AtanP2 q11EdgeS000G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e367f25829942466 : q11EdgeS000G013082E0AtanP3 = N3.frac (1617549463520361104896109962384802922414734814541435511263561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP3_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP3 = N3.frac (1617549463520361104896109962384802922414734814541435511263561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e367f25829942466
  have hBridge2 : q11EdgeS000G013082E0AtanP2 = N3.frac (13779656131437862226390019257936250182641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8218ca26020586d
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13779656131437862226390019257936250182641 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1617549463520361104896109962384802922414734814541435511263561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP2 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (1617549463520361104896109962384802922414734814541435511263561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1617549463520361104896109962384802922414734814541435511263561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1617549463520361104896109962384802922414734814541435511263561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP2 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 2 q11EdgeS000G013082E0AtanP2 q11EdgeS000G013082E0AtanP3 q11EdgeS000G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_288f97fb047dea95 : q11EdgeS000G013082E0AtanP4 = N3.frac (189878923100673070986008801058957864949835635207631332888808078639969305857734881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP4_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP4 = N3.frac (189878923100673070986008801058957864949835635207631332888808078639969305857734881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_288f97fb047dea95
  have hBridge2 : q11EdgeS000G013082E0AtanP3 = N3.frac (1617549463520361104896109962384802922414734814541435511263561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e367f25829942466
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1617549463520361104896109962384802922414734814541435511263561 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (189878923100673070986008801058957864949835635207631332888808078639969305857734881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP3 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (189878923100673070986008801058957864949835635207631332888808078639969305857734881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189878923100673070986008801058957864949835635207631332888808078639969305857734881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (189878923100673070986008801058957864949835635207631332888808078639969305857734881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP3 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 3 q11EdgeS000G013082E0AtanP3 q11EdgeS000G013082E0AtanP4 q11EdgeS000G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b284079bc3a40c2 : q11EdgeS000G013082E0AtanP5 = N3.frac (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP5_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP5 = N3.frac (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b284079bc3a40c2
  have hBridge2 : q11EdgeS000G013082E0AtanP4 = N3.frac (189878923100673070986008801058957864949835635207631332888808078639969305857734881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_288f97fb047dea95
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189878923100673070986008801058957864949835635207631332888808078639969305857734881 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP4 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP4 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 4 q11EdgeS000G013082E0AtanP4 q11EdgeS000G013082E0AtanP5 q11EdgeS000G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_575cb9013fa37781 : q11EdgeS000G013082E0AtanP6 = N3.frac (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanP6_exact : (q11EdgeS000G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G013082E0AtanP6 = N3.frac (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_575cb9013fa37781
  have hBridge2 : q11EdgeS000G013082E0AtanP5 = N3.frac (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b284079bc3a40c2
  have hBridge3 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10834517989 : Int) * (10834517989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117386780053964604121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E0AtanDown ^ 2) = (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanDown) := pow_two q11EdgeS000G013082E0AtanDown
  have hBridge10 : (q11EdgeS000G013082E0AtanDown ^ 2) = N3.frac (117386780053964604121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22289275382902368551808622312376950001104573509115735172923672906992871388827215452477009198938044601 : Int) * (117386780053964604121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E0AtanP5 * (q11EdgeS000G013082E0AtanDown ^ 2)) = N3.frac (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E0AtanP5 * (q11EdgeS000G013082E0AtanDown ^ 2)) = q11EdgeS000G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E0AtanDown ^ 2) 5 q11EdgeS000G013082E0AtanP5 q11EdgeS000G013082E0AtanP6 q11EdgeS000G013082E0AtanP5_exact hBridge19
def q11EdgeS000G013082E0AtanSeries : QI := ⟨((1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Rat) / (45045 * 2 ^ 520)), ((1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G013082E0AtanShifted : QI := ⟨((1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Rat) / (45045 * 2 ^ 520)), ((1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G013082E0AtanPositive : QI := ⟨((4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G013082E0AtanValue : QI := ⟨((1716274658845 : Rat) / 1099511627776), ((1716274658847 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c24c35f378ba986 : q11EdgeS000G013082E0AtanSeries.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b8cd995a8489b97 : q11EdgeS000G013082E0AtanSeries.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanSeries_exact : atser q11EdgeS000G013082E0AtanRatio = q11EdgeS000G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082E0AtanRatio q11EdgeS000G013082E0AtanDown q11EdgeS000G013082E0AtanUp q11EdgeS000G013082E0AtanH0 q11EdgeS000G013082E0AtanP6 q11EdgeS000G013082E0AtanSeries
    q11EdgeS000G013082E0AtanDown_exact q11EdgeS000G013082E0AtanUp_exact q11EdgeS000G013082E0AtanH0_exact q11EdgeS000G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0AtanDown = N3.frac (10834517989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082E0AtanUp = N3.frac (5417258995) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082E0AtanH0 = N3.frac (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7838edbe54645ab
  have hBridge7 : q11EdgeS000G013082E0AtanP6 = N3.frac (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_575cb9013fa37781
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10834517989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10834517989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10834517989 : Int) * (8947206243622480572250699125283829599030085205122871956641806065687630806204080671871929461829605785251977695773583204398173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (96938666997820882284853213890714216521502115107106511169579275848141951624608684844603626058331952733091023242685656499040269287234097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) = N3.frac (96938666997820882284853213890714216521502115107106511169579275848141951624608684844603626058331952733091023242685656499040269287234097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10834517989 : Int) * (2616466266935008020852354360377676688492492032843415621424227581703834141863718355399647278257412165482541690498806400721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) = N3.frac (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat)) = N3.frac (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((96938666997820882284853213890714216521502115107106511169579275848141951624608684844603626058331952733091023242685656499040269287234097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) - ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat))) = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((96938666997820882284853213890714216521502115107106511169579275848141951624608684844603626058331952733091023242685656499040269287234097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28348150836719020295784120430514526915497854221281165370524407534400158280294834508006973720534820679508042811151788331640017070069 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1523491546884972784931581110094391236505694516362201454879434287086642261546493536531194252721172711449962472121617491971897397228053993818817126975719295669021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) + ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat))) = N3.frac (1523491546884972784931581110094391236505694516362201454879434287086642261546493536531194252721172711449962472121617491971897397228053993818817126975719295669021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5417258995 : Int) * 1099511627776 - (10834517989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082E0AtanUp - q11EdgeS000G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1523491546884972784931581110094391236505694516362201454879434287086642261546493536531194252721172711449962472121617491971897397228053993818817126975719295669021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) + ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G013082E0AtanUp - q11EdgeS000G013082E0AtanDown)) = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082E0AtanSeries.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c24c35f378ba986
  have hBridge52 : q11EdgeS000G013082E0AtanSeries.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b8cd995a8489b97
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) - ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat))) = q11EdgeS000G013082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanH0) + ((q11EdgeS000G013082E0AtanDown * q11EdgeS000G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G013082E0AtanUp - q11EdgeS000G013082E0AtanDown)) = q11EdgeS000G013082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9afed1ec50b7eadb : q11EdgeS000G013082E0AtanShifted.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_324912985c158639 : q11EdgeS000G013082E0AtanShifted.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanShifted_exact : atanS q11EdgeS000G013082E0AtanReduced = q11EdgeS000G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082E0AtanReduced q11EdgeS000G013082E0AtanRatio q11EdgeS000G013082E0AtanIndex q11EdgeS000G013082E0AtanSeries q11EdgeS000G013082E0AtanShifted
    q11EdgeS000G013082E0AtanIndex_exact q11EdgeS000G013082E0AtanRatio_exact q11EdgeS000G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0AtanSeries.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c24c35f378ba986
  have hBridge5 : q11EdgeS000G013082E0AtanSeries.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b8cd995a8489b97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082E0AtanSeries.lo) = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082E0AtanSeries.hi) = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082E0AtanShifted.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9afed1ec50b7eadb
  have hBridge17 : q11EdgeS000G013082E0AtanShifted.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324912985c158639
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082E0AtanSeries.lo) = q11EdgeS000G013082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082E0AtanSeries.hi) = q11EdgeS000G013082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_850fd32d982680cd : q11EdgeS000G013082E0AtanPositive.lo = N3.frac (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_975dd34dc041b6dd : q11EdgeS000G013082E0AtanPositive.hi = N3.frac (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E0AtanPositive_exact : atanP q11EdgeS000G013082E0AtanMagnitude = q11EdgeS000G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082E0AtanMagnitude q11EdgeS000G013082E0AtanReduced q11EdgeS000G013082E0AtanShifted q11EdgeS000G013082E0AtanPositive
    q11EdgeS000G013082E0AtanReduced_exact q11EdgeS000G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0AtanMagnitude = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (30079798693247522081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29783394260747522080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082E0AtanShifted.lo = N3.frac (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9afed1ec50b7eadb
  have hBridge24 : q11EdgeS000G013082E0AtanShifted.hi = N3.frac (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324912985c158639
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1523491547025591948380564980156975283721727692604647058215777912577092986792818406506330595079491899862457467962511896084261158556379447883290667787341136646941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082E0AtanShifted.hi) = N3.frac (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1523491546884972784931580913641705938042883866578246871413762762686512508068017518797050039328075829006759331633289608665590088237317312536923988710401000090851 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082E0AtanShifted.lo) = N3.frac (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082E0AtanPositive.lo = N3.frac (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_850fd32d982680cd
  have hBridge46 : q11EdgeS000G013082E0AtanPositive.hi = N3.frac (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_975dd34dc041b6dd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082E0AtanShifted.hi) = q11EdgeS000G013082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082E0AtanShifted.lo) = q11EdgeS000G013082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082E0AtanValue_exact : atanI q11EdgeS000G013082E0AtanArgument = q11EdgeS000G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082E0AtanArgument q11EdgeS000G013082E0AtanMagnitude q11EdgeS000G013082E0AtanPositive q11EdgeS000G013082E0AtanValue
    q11EdgeS000G013082E0AtanMagnitude_exact q11EdgeS000G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0AtanArgument = N3.frac (30079798693247522081) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (30079798693247522081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30079798693247522081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082E0AtanPositive.lo = N3.frac (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_850fd32d982680cd
  have hBridge10 : q11EdgeS000G013082E0AtanPositive.hi = N3.frac (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_975dd34dc041b6dd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716274658845 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2564044860603416797924686200686349770698869432288023040166970151505214695601549434986488613028319396281589890463222571647444249104712880507345905440992671680112748749737951232 rfl
  have hInt13 : (4603216300498892752457671938689592461395466646774486373241836824362822896268290687453286844388467386147737101116423343032050017161229342820219073873045736313916157377825686807 : Int) * 1099511627776 < ((1716274658845 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 384952738050217412770196397185634305533103386992174028678527042012592241579421871507849413148087658895643923267296296324759577317475270094397765064276166719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G013082E0AtanPositive.lo) = N3.frac (1716274658845) 1099511627776 := root129_rdn_cert (1716274658845 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716274658847 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2564044876815706667851967476201209135153272885152863263067566058216026852497527394751861434605297937539348954604567421851814273007553775058813105883807475385878453218101428223 rfl
  have hInt17 : (4603216300501574850163933498996460587925298402026617903631274870486860990963195680586961705104176778943783355920332841980930248087469029280181386169923754256486528867559062249 : Int) * 1099511627776 ≤ (1716274658847 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 384952721837927542842915121670774941078699934127333805777931135301780084683443911742476591571109117637884859125951446120389553414634375542930564621461363014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G013082E0AtanPositive.hi) = N3.frac (1716274658847) 1099511627776 := root129_rup_cert (1716274658847 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082E0AtanValue.lo = N3.frac (1716274658845) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082E0AtanValue.hi = N3.frac (1716274658847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716274658845 : Int) * 1099511627776 = (1716274658845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082E0AtanPositive.lo) = q11EdgeS000G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716274658847 : Int) * 1099511627776 = (1716274658847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082E0AtanPositive.hi) = q11EdgeS000G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082E0 : EV := ⟨⟨((-140945134683 : Rat) / 549755813888), ((-281890269113 : Rat) / 1099511627776)⟩, ⟨((965444321337 : Rat) / 1099511627776), ((482722160721 : Rat) / 549755813888)⟩, ⟨((1716274658845 : Rat) / 1099511627776), ((1716274658847 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082E0AtU_exact : edge q11EdgeS000G013082E0U q11EdgeS000G013082Y = q11EdgeS000G013082E0 := by
  refine q11Edge082_exact q11EdgeS000G013082E0U q11EdgeS000G013082Y q11EdgeS000G013082E0LogArgument q11EdgeS000G013082E0AtanArgument q11EdgeS000G013082E0LogValue q11EdgeS000G013082E0AtanValue q11EdgeS000G013082E0
    q11EdgeS000G013082E0LogArgument_exact q11EdgeS000G013082E0AtanArgument_exact q11EdgeS000G013082E0LogValue_exact q11EdgeS000G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E0U = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (30079798693247522081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30079798693247522081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082E0LogValue.lo = N3.frac (965444321337) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G013082E0LogValue.hi = N3.frac (482722160721) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965444321337 : Int) * (1099511627776 : Int) = (965444321337 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) = N3.frac (965444321337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482722160721 : Int) * (549755813888 : Int) = (482722160721 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) = N3.frac (482722160721) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082E0AtanValue.lo = N3.frac (1716274658845) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082E0AtanValue.hi = N3.frac (1716274658847) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965444321337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134067306439 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134067306439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30079798693247522081 : Int) * (-134067306439 : Int) * (13745368976461646451672350720000 : Int) = (-4032717589031047302910845979559 : Int) * 12501340258005845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4032717589031047302910845979559) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1716274658845 : Int) * (85908556102885290322952192 : Int) = (3179446351681770815390625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.lo) = N3.frac (3179446351681770815390625) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (808551116262449791274844160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4032717589031047302910845979559 : Int) * 85908556102885290322952192 + (3179446351681770815390625 : Int) * 13745368976461646451672350720000) * (808551116262449791274844160000 : Int) = (-207294480750703763085196822327 : Int) * 13745368976461646451672350720000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.lo)) = N3.frac (-207294480750703763085196822327) (808551116262449791274844160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482722160721 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67033653167 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67033653167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30079798693247522081 : Int) * (-67033653167 : Int) * (6872684488230823225836175360000 : Int) = (-2016358792936334220059928080527 : Int) * 12501340258005845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2016358792936334220059928080527) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1716274658847 : Int) * (85908556102885290322952192 : Int) = (3179446351685475870796875 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.hi) = N3.frac (3179446351685475870796875) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185748229411643870968545280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2016358792936334220059928080527 : Int) * 85908556102885290322952192 + (3179446351685475870796875 : Int) * 6872684488230823225836175360000) * (185748229411643870968545280000 : Int) = (-47621704994635031091788596771 : Int) * 6872684488230823225836175360000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.hi)) = N3.frac (-47621704994635031091788596771) (185748229411643870968545280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (808551116262449791274844160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-281890269366 : Int) * 808551116262449791274844160000 ≤ (-207294480750703763085196822327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214961806142878915969572405248 rfl
  have hInt80 : (-207294480750703763085196822327 : Int) * 1099511627776 < ((-281890269366 : Int)+1) * 808551116262449791274844160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593589310119570875305271754751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.lo))) = N3.frac (-281890269366) 1099511627776 := root129_rdn_cert (-281890269366 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185748229411643870968545280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-281890269113 : Int)-1) * 185748229411643870968545280000 < (-47621704994635031091788596771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177668289687070305337374408703 rfl
  have hInt84 : (-47621704994635031091788596771 : Int) * 1099511627776 ≤ (-281890269113 : Int) * 185748229411643870968545280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8079939724573565631170871296 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.hi))) = N3.frac (-281890269113) 1099511627776 := root129_rup_cert (-281890269113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082E0.g.lo = N3.frac (-140945134683) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-281890269366 : Int) * 549755813888 = (-140945134683 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.lo))) = q11EdgeS000G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082E0.g.hi = N3.frac (-281890269113) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-281890269113 : Int) * 1099511627776 = (-281890269113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E0AtanValue.hi))) = q11EdgeS000G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082E0.l.lo = N3.frac (965444321337) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965444321337 : Int) * 1099511627776 = (965444321337 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.lo) = q11EdgeS000G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082E0.l.hi = N3.frac (482722160721) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482722160721 : Int) * 549755813888 = (482722160721 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E0LogValue.hi) = q11EdgeS000G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082E0.a.lo = N3.frac (1716274658845) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716274658845 : Int) * 1099511627776 = (1716274658845 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082E0AtanValue.lo = q11EdgeS000G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082E0.a.hi = N3.frac (1716274658847) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716274658847 : Int) * 1099511627776 = (1716274658847 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082E0AtanValue.hi = q11EdgeS000G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082E0_exact : edge (q11EdgeS000G013082X) q11EdgeS000G013082Y = q11EdgeS000G013082E0 := by
  rw [q11EdgeS000G013082E0U_exact]
  exact q11EdgeS000G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
