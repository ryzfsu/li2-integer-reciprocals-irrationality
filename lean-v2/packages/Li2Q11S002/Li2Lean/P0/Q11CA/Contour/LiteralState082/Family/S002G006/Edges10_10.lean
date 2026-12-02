/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082F01U : Rat := ((4890448472347917166469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082F01LogArgument : Rat := ((23952658780544603713103452725459817857927961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082F01AtanArgument : Rat := ((4890448472347917166469 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082F01U_exact : q11EdgeS002G006082X + frequencyEdge 1 = q11EdgeS002G006082F01U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 2 + (3 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (4890448472347917166469 : Int) * 1255518204436151405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G006082X + frequencyEdge 1) = N3.frac (4890448472347917166469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082F01U = N3.frac (4890448472347917166469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890448472347917166469 : Int) * 1255518204436151405000 = (4890448472347917166469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X + frequencyEdge 1) = q11EdgeS002G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082F01LogArgument_exact : q11EdgeS002G006082F01U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082F01LogArgument := by
  have hBridge1 : q11EdgeS002G006082F01U = N3.frac (4890448472347917166469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890448472347917166469 : Int) * (4890448472347917166469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (23916486260690076734402827725459817857927961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082F01U * q11EdgeS002G006082F01U) = N3.frac (23916486260690076734402827725459817857927961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01U ^ 2) = (q11EdgeS002G006082F01U * q11EdgeS002G006082F01U) := pow_two q11EdgeS002G006082F01U
  have hBridge8 : (q11EdgeS002G006082F01U ^ 2) = N3.frac (23916486260690076734402827725459817857927961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23916486260690076734402827725459817857927961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082F01U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082F01LogArgument = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 = (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082F01U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082F01AtanArgument_exact : q11EdgeS002G006082F01U / q11EdgeS002G006082Y = q11EdgeS002G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G006082F01U = N3.frac (4890448472347917166469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4890448472347917166469 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (4890448472347917166469 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082F01U / q11EdgeS002G006082Y) = N3.frac (4890448472347917166469) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082F01AtanArgument = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4890448472347917166469 : Int) * 190190745975000000000 = (4890448472347917166469 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082F01U / q11EdgeS002G006082Y) = q11EdgeS002G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082F01LogK : Int := 4
def q11EdgeS002G006082F01LogDown : Rat := ((65263079221 : Rat) / 68719476736)
def q11EdgeS002G006082F01LogUp : Rat := ((1044209267537 : Rat) / 1099511627776)
def q11EdgeS002G006082F01LogY : Rat := ((-3456397515 : Rat) / 133982555957)
theorem q11EdgeS002G006082F01LogK_exact : logRed q11EdgeS002G006082F01LogArgument = q11EdgeS002G006082F01LogK := by
  have hBridge1 : q11EdgeS002G006082F01LogArgument = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-450209334540265196947466150074606259542359 : Int) * 23952658780544603713103452725459817857927961 + (6841041023412781777021428843553732136742394 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082F01LogArgument.num = (23952658780544603713103452725459817857927961 : Int) ∧ q11EdgeS002G006082F01LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-450209334540265196947466150074606259542359) (6841041023412781777021428843553732136742394) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23952658780544603713103452725459817857927961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23952658780544603713103452725459817857927961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23952658780544603713103452725459817857927961 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25221215386729242776729300609335584400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23952658780544603713103452725459817857927961 : Int) * 1 * (25221215386729242776729300609335584400000000 : Int) = (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (23952658780544603713103452725459817857927961) (25221215386729242776729300609335584400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25221215386729242776729300609335584400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25221215386729242776729300609335584399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23952658780544603713103452725459817857927961 : Int) * 3 ≤ (4 : Int) * 25221215386729242776729300609335584400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29026885205283159967606844260962884026216117 rfl
  have hBridge42 : (q11EdgeS002G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25221215386729242776729300609335584400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25221215386729242776729300609335584399999999 rfl
  have hInt45 : (2 : Int) * 25221215386729242776729300609335584400000000 ≤ (23952658780544603713103452725459817857927961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21415545568175325585851756957708284773783883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23952658780544603713103452725459817857927961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G006082F01LogDown_exact : rdn (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK) = q11EdgeS002G006082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogArgument = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25221215386729242776729300609335584400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23952658780544603713103452725459817857927961 : Int) * 1 * (25221215386729242776729300609335584400000000 : Int) = (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK) = N3.frac (23952658780544603713103452725459817857927961) (25221215386729242776729300609335584400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25221215386729242776729300609335584400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044209267536 : Int) * 25221215386729242776729300609335584400000000 ≤ (23952658780544603713103452725459817857927961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15460813726809231832318901106337867254644736 rfl
  have hInt18 : (23952658780544603713103452725459817857927961 : Int) * 1099511627776 < ((1044209267536 : Int)+1) * 25221215386729242776729300609335584400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9760401659920010944410399502997717145355263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK)) = N3.frac (1044209267536) 1099511627776 := root129_rdn_cert (1044209267536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F01LogDown = N3.frac (65263079221) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044209267536 : Int) * 68719476736 = (65263079221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK)) = q11EdgeS002G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F01LogUp_exact : rup (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK) = q11EdgeS002G006082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogArgument = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25221215386729242776729300609335584400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23952658780544603713103452725459817857927961 : Int) * 1 * (25221215386729242776729300609335584400000000 : Int) = (23952658780544603713103452725459817857927961 : Int) * 1576325961670577673545581288083474025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK) = N3.frac (23952658780544603713103452725459817857927961) (25221215386729242776729300609335584400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25221215386729242776729300609335584400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044209267537 : Int)-1) * 25221215386729242776729300609335584400000000 < (23952658780544603713103452725459817857927961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15460813726809231832318901106337867254644735 rfl
  have hInt18 : (23952658780544603713103452725459817857927961 : Int) * 1099511627776 ≤ (1044209267537 : Int) * 25221215386729242776729300609335584400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9760401659920010944410399502997717145355264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK)) = N3.frac (1044209267537) 1099511627776 := root129_rup_cert (1044209267537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F01LogUp = N3.frac (1044209267537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044209267537 : Int) * 1099511627776 = (1044209267537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082F01LogArgument / pow2z q11EdgeS002G006082F01LogK)) = q11EdgeS002G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F01LogY_exact : logCoordinate q11EdgeS002G006082F01LogDown = q11EdgeS002G006082F01LogY := by
  have hBridge1 : q11EdgeS002G006082F01LogDown = N3.frac (65263079221) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((65263079221 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-3456397515 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082F01LogDown - (1 : Rat)) = N3.frac (-3456397515) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((65263079221 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (133982555957 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082F01LogDown + (1 : Rat)) = N3.frac (133982555957) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3456397515 : Int) * 68719476736 * (133982555957 : Int) = (-3456397515 : Int) * 68719476736 * (133982555957 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082F01LogDown - (1 : Rat)) / (q11EdgeS002G006082F01LogDown + (1 : Rat))) = N3.frac (-3456397515) (133982555957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082F01LogDown = ((q11EdgeS002G006082F01LogDown - (1 : Rat)) / (q11EdgeS002G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082F01LogDown = N3.frac (-3456397515) (133982555957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt23 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3456397515 : Int) * 133982555957 = (-3456397515 : Int) * 133982555957 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082F01LogDown = q11EdgeS002G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082F01LogH0 : Rat := ((143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948 : Rat) / 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173)
def q11EdgeS002G006082F01LogH1 : Rat := ((7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757 : Rat) / 23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831)
def q11EdgeS002G006082F01LogH2 : Rat := ((445642682922955698366770158831407330372298834153144235879557476983648 : Rat) / 2227154165871370253887810206989972019721118663924880341481490213293865)
def q11EdgeS002G006082F01LogH3 : Rat := ((3546586693893959599283719026664548261616197511 : Rat) / 24813256164164773822505233744756171874024511677)
def q11EdgeS002G006082F01LogH4 : Rat := ((197572098462512281621364 : Rat) / 1777181204776292982399051)
def q11EdgeS002G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F01LogP1 : Rat := ((11946683781698175225 : Rat) / 17951325300770636185849)
def q11EdgeS002G006082F01LogP2 : Rat := ((142723253379890213235094500094803800625 : Rat) / 322250080054087971720847191490339894467850801)
def q11EdgeS002G006082F01LogP3 : Rat := ((1705069576424733681557571864385605607803797327957214515625 : Rat) / 5784816015250312347760545992181745505769139386817871016835039515049)
def q11EdgeS002G006082F01LogP4 : Rat := ((20369927055340343175869255743683982131483362250107270471055885612944750390625 : Rat) / 103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601)
def q11EdgeS002G006082F01LogP5 : Rat := ((243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625 : Rat) / 1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249)
def q11EdgeS002G006082F01LogP6 : Rat := ((2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625 : Rat) / 33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401)
theorem q11EdgeS002G006082F01LogH6_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 6 0 = q11EdgeS002G006082F01LogH6 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082F01LogH5_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 5 1 = q11EdgeS002G006082F01LogH5 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17951325300770636185849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH6)) = q11EdgeS002G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 5 0 q11EdgeS002G006082F01LogH6 q11EdgeS002G006082F01LogH5 q11EdgeS002G006082F01LogH6_exact hBridge32
theorem q11EdgeS002G006082F01LogH4_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 4 2 = q11EdgeS002G006082F01LogH4 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH4 = N3.frac (197572098462512281621364) (1777181204776292982399051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197464578308476998044339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (1 : Int) * (197464578308476998044339 : Int) = (11946683781698175225 : Int) * 17951325300770636185849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH5) = N3.frac (11946683781698175225) (197464578308476998044339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197464578308476998044339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1777181204776292982399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197464578308476998044339 + (11946683781698175225 : Int) * 9) * (1777181204776292982399051 : Int) = (197572098462512281621364 : Int) * 9 * 197464578308476998044339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH5)) = N3.frac (197572098462512281621364) (1777181204776292982399051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1777181204776292982399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1777181204776292982399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197572098462512281621364 : Int) * 1777181204776292982399051 = (197572098462512281621364 : Int) * 1777181204776292982399051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH5)) = q11EdgeS002G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 4 1 q11EdgeS002G006082F01LogH5 q11EdgeS002G006082F01LogH4 q11EdgeS002G006082F01LogH5_exact hBridge32
theorem q11EdgeS002G006082F01LogH3_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 3 3 = q11EdgeS002G006082F01LogH3 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH3 = N3.frac (3546586693893959599283719026664548261616197511) (24813256164164773822505233744756171874024511677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH4 = N3.frac (197572098462512281621364) (1777181204776292982399051) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1777181204776292982399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3544750880594967688929319106393738839146358811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (197572098462512281621364 : Int) * (3544750880594967688929319106393738839146358811 : Int) = (262259042713130050628560038687060352834100 : Int) * 17951325300770636185849 * 1777181204776292982399051 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH4) = N3.frac (262259042713130050628560038687060352834100) (3544750880594967688929319106393738839146358811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3544750880594967688929319106393738839146358811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24813256164164773822505233744756171874024511677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3544750880594967688929319106393738839146358811 + (262259042713130050628560038687060352834100 : Int) * 7) * (24813256164164773822505233744756171874024511677 : Int) = (3546586693893959599283719026664548261616197511 : Int) * 7 * 3544750880594967688929319106393738839146358811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH4)) = N3.frac (3546586693893959599283719026664548261616197511) (24813256164164773822505233744756171874024511677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24813256164164773822505233744756171874024511677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24813256164164773822505233744756171874024511677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3546586693893959599283719026664548261616197511 : Int) * 24813256164164773822505233744756171874024511677 = (3546586693893959599283719026664548261616197511 : Int) * 24813256164164773822505233744756171874024511677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH4)) = q11EdgeS002G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 3 2 q11EdgeS002G006082F01LogH4 q11EdgeS002G006082F01LogH3 q11EdgeS002G006082F01LogH4_exact hBridge32
theorem q11EdgeS002G006082F01LogH2_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 2 4 = q11EdgeS002G006082F01LogH2 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH2 = N3.frac (445642682922955698366770158831407330372298834153144235879557476983648) (2227154165871370253887810206989972019721118663924880341481490213293865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH3 = N3.frac (3546586693893959599283719026664548261616197511) (24813256164164773822505233744756171874024511677) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24813256164164773822505233744756171874024511677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (445430833174274050777562041397994403944223732784976068296298042658773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (3546586693893959599283719026664548261616197511 : Int) * (445430833174274050777562041397994403944223732784976068296298042658773 : Int) = (42369949736329517841623486682585285615020273633633516651886864975 : Int) * 17951325300770636185849 * 24813256164164773822505233744756171874024511677 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH3) = N3.frac (42369949736329517841623486682585285615020273633633516651886864975) (445430833174274050777562041397994403944223732784976068296298042658773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (445430833174274050777562041397994403944223732784976068296298042658773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2227154165871370253887810206989972019721118663924880341481490213293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 445430833174274050777562041397994403944223732784976068296298042658773 + (42369949736329517841623486682585285615020273633633516651886864975 : Int) * 5) * (2227154165871370253887810206989972019721118663924880341481490213293865 : Int) = (445642682922955698366770158831407330372298834153144235879557476983648 : Int) * 5 * 445430833174274050777562041397994403944223732784976068296298042658773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH3)) = N3.frac (445642682922955698366770158831407330372298834153144235879557476983648) (2227154165871370253887810206989972019721118663924880341481490213293865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2227154165871370253887810206989972019721118663924880341481490213293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2227154165871370253887810206989972019721118663924880341481490213293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (445642682922955698366770158831407330372298834153144235879557476983648 : Int) * 2227154165871370253887810206989972019721118663924880341481490213293865 = (445642682922955698366770158831407330372298834153144235879557476983648 : Int) * 2227154165871370253887810206989972019721118663924880341481490213293865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH3)) = q11EdgeS002G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 2 3 q11EdgeS002G006082F01LogH3 q11EdgeS002G006082F01LogH2 q11EdgeS002G006082F01LogH3_exact hBridge32
theorem q11EdgeS002G006082F01LogH1_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 1 5 = q11EdgeS002G006082F01LogH1 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH1 = N3.frac (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757) (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH2 = N3.frac (445642682922955698366770158831407330372298834153144235879557476983648) (2227154165871370253887810206989972019721118663924880341481490213293865) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2227154165871370253887810206989972019721118663924880341481490213293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (445642682922955698366770158831407330372298834153144235879557476983648 : Int) * (7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277 : Int) = (1064790442501627438935831899647643951065730944722381237047611348216098295641315752744160 : Int) * 17951325300770636185849 * 2227154165871370253887810206989972019721118663924880341481490213293865 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH2) = N3.frac (1064790442501627438935831899647643951065730944722381237047611348216098295641315752744160) (7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277 + (1064790442501627438935831899647643951065730944722381237047611348216098295641315752744160 : Int) * 3) * (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 : Int) = (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757 : Int) * 3 * 7996073785304690195193698918068139677076275930457203133870382281243514277057981119718303277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH2)) = N3.frac (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757) (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757 : Int) * 23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 = (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757 : Int) * 23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH2)) = q11EdgeS002G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 1 4 q11EdgeS002G006082F01LogH2 q11EdgeS002G006082F01LogH1 q11EdgeS002G006082F01LogH2_exact hBridge32
theorem q11EdgeS002G006082F01LogH0_exact : hsum (q11EdgeS002G006082F01LogY ^ 2) 0 6 = q11EdgeS002G006082F01LogH0 := by
  have hBridge1 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt2 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge6 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge8 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F01LogH0 = N3.frac (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948) (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F01LogH1 = N3.frac (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757) (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831) := rfl
  have hInt19 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11946683781698175225 : Int) * (7999268156632195077510506413767082608929473123291370277581525115288162571944905066976535757 : Int) * (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) = (31854909050764167786671607623644157057026892777661116179811359728055346897584968944245837072819480046288006775 : Int) * 17951325300770636185849 * 23988221355914070585581096754204419031228827791371609401611146843730542831173943359154909831 := rfl
  have hBridge23 : ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH1) = N3.frac (31854909050764167786671607623644157057026892777661116179811359728055346897584968944245837072819480046288006775) (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 + (31854909050764167786671607623644157057026892777661116179811359728055346897584968944245837072819480046288006775 : Int) * 1) * (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) = (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948 : Int) * 1 * 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH1)) = N3.frac (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948) (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948 : Int) * 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 = (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948 : Int) * 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F01LogY ^ 2) * q11EdgeS002G006082F01LogH1)) = q11EdgeS002G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 0 5 q11EdgeS002G006082F01LogH1 q11EdgeS002G006082F01LogH0 q11EdgeS002G006082F01LogH1_exact hBridge32
theorem q11EdgeS002G006082F01LogP0_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F01LogP0 := by
  have hBridge1 : q11EdgeS002G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082F01LogP1_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F01LogP1 := by
  have hBridge1 : q11EdgeS002G006082F01LogP1 = N3.frac (11946683781698175225) (17951325300770636185849) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11946683781698175225 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 1 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP0 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11946683781698175225 : Int) * 17951325300770636185849 = (11946683781698175225 : Int) * 17951325300770636185849 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP0 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 0 q11EdgeS002G006082F01LogP0 q11EdgeS002G006082F01LogP1 q11EdgeS002G006082F01LogP0_exact hBridge19
theorem q11EdgeS002G006082F01LogP2_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F01LogP2 := by
  have hBridge1 : q11EdgeS002G006082F01LogP2 = N3.frac (142723253379890213235094500094803800625) (322250080054087971720847191490339894467850801) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP1 = N3.frac (11946683781698175225) (17951325300770636185849) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (322250080054087971720847191490339894467850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11946683781698175225 : Int) * (11946683781698175225 : Int) * (322250080054087971720847191490339894467850801 : Int) = (142723253379890213235094500094803800625 : Int) * 17951325300770636185849 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP1 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (142723253379890213235094500094803800625) (322250080054087971720847191490339894467850801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322250080054087971720847191490339894467850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (322250080054087971720847191490339894467850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142723253379890213235094500094803800625 : Int) * 322250080054087971720847191490339894467850801 = (142723253379890213235094500094803800625 : Int) * 322250080054087971720847191490339894467850801 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP1 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 1 q11EdgeS002G006082F01LogP1 q11EdgeS002G006082F01LogP2 q11EdgeS002G006082F01LogP1_exact hBridge19
theorem q11EdgeS002G006082F01LogP3_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F01LogP3 := by
  have hBridge1 : q11EdgeS002G006082F01LogP3 = N3.frac (1705069576424733681557571864385605607803797327957214515625) (5784816015250312347760545992181745505769139386817871016835039515049) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP2 = N3.frac (142723253379890213235094500094803800625) (322250080054087971720847191490339894467850801) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (322250080054087971720847191490339894467850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5784816015250312347760545992181745505769139386817871016835039515049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142723253379890213235094500094803800625 : Int) * (11946683781698175225 : Int) * (5784816015250312347760545992181745505769139386817871016835039515049 : Int) = (1705069576424733681557571864385605607803797327957214515625 : Int) * 322250080054087971720847191490339894467850801 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP2 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (1705069576424733681557571864385605607803797327957214515625) (5784816015250312347760545992181745505769139386817871016835039515049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5784816015250312347760545992181745505769139386817871016835039515049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5784816015250312347760545992181745505769139386817871016835039515049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1705069576424733681557571864385605607803797327957214515625 : Int) * 5784816015250312347760545992181745505769139386817871016835039515049 = (1705069576424733681557571864385605607803797327957214515625 : Int) * 5784816015250312347760545992181745505769139386817871016835039515049 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP2 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 2 q11EdgeS002G006082F01LogP2 q11EdgeS002G006082F01LogP3 q11EdgeS002G006082F01LogP2_exact hBridge19
theorem q11EdgeS002G006082F01LogP4_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F01LogP4 := by
  have hBridge1 : q11EdgeS002G006082F01LogP4 = N3.frac (20369927055340343175869255743683982131483362250107270471055885612944750390625) (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP3 = N3.frac (1705069576424733681557571864385605607803797327957214515625) (5784816015250312347760545992181745505769139386817871016835039515049) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (5784816015250312347760545992181745505769139386817871016835039515049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1705069576424733681557571864385605607803797327957214515625 : Int) * (11946683781698175225 : Int) * (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 : Int) = (20369927055340343175869255743683982131483362250107270471055885612944750390625 : Int) * 5784816015250312347760545992181745505769139386817871016835039515049 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP3 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (20369927055340343175869255743683982131483362250107270471055885612944750390625) (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20369927055340343175869255743683982131483362250107270471055885612944750390625 : Int) * 103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 = (20369927055340343175869255743683982131483362250107270471055885612944750390625 : Int) * 103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP3 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 3 q11EdgeS002G006082F01LogP3 q11EdgeS002G006082F01LogP4 q11EdgeS002G006082F01LogP3_exact hBridge19
theorem q11EdgeS002G006082F01LogP5_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F01LogP5 := by
  have hBridge1 : q11EdgeS002G006082F01LogP5 = N3.frac (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625) (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP4 = N3.frac (20369927055340343175869255743683982131483362250107270471055885612944750390625) (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20369927055340343175869255743683982131483362250107270471055885612944750390625 : Int) * (11946683781698175225 : Int) * (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 : Int) = (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625 : Int) * 103845114094866106431086998935949865936055531564379261478836133522643042559194559996341601 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP4 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625) (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625 : Int) * 1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 = (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625 : Int) * 1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP4 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 4 q11EdgeS002G006082F01LogP4 q11EdgeS002G006082F01LogP5 q11EdgeS002G006082F01LogP4_exact hBridge19
theorem q11EdgeS002G006082F01LogP6_exact : (q11EdgeS002G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F01LogP6 := by
  have hBridge1 : q11EdgeS002G006082F01LogP6 = N3.frac (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625) (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401) := rfl
  have hBridge2 : q11EdgeS002G006082F01LogP5 = N3.frac (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625) (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249) := rfl
  have hBridge3 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hInt4 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge8 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge10 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge9.trans hBridge8
  have hInt11 : (1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243353077186409345659227099718000254719115199818248569669468728432023592066165065969668447265625 : Int) * (11946683781698175225 : Int) * (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 : Int) = (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625 : Int) * 1864157424012583339133986596712388082532614172109434740352977960516525901935418175280029164994895786788326204249 * 17951325300770636185849 := rfl
  have hBridge15 : (q11EdgeS002G006082F01LogP5 * (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625) (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625 : Int) * 33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 = (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625 : Int) * 33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 := rfl
  have hBridge19 : (q11EdgeS002G006082F01LogP5 * (q11EdgeS002G006082F01LogY ^ 2)) = q11EdgeS002G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01LogY ^ 2) 5 q11EdgeS002G006082F01LogP5 q11EdgeS002G006082F01LogP6 q11EdgeS002G006082F01LogP5_exact hBridge19
def q11EdgeS002G006082F01LogPositive : QI := ⟨((2991751933981 : Rat) / 1099511627776), ((2991751933983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082F01LogPositive_exact : logPos q11EdgeS002G006082F01LogArgument q11EdgeS002G006082F01LogK = q11EdgeS002G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082F01LogArgument q11EdgeS002G006082F01LogK q11EdgeS002G006082F01LogDown q11EdgeS002G006082F01LogUp q11EdgeS002G006082F01LogY q11EdgeS002G006082F01LogH0 q11EdgeS002G006082F01LogP6 q11EdgeS002G006082F01LogPositive
    q11EdgeS002G006082F01LogDown_exact q11EdgeS002G006082F01LogUp_exact q11EdgeS002G006082F01LogY_exact q11EdgeS002G006082F01LogH0_exact q11EdgeS002G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01LogDown = N3.frac (65263079221) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G006082F01LogUp = N3.frac (1044209267537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082F01LogY = N3.frac (-3456397515) (133982555957) := rfl
  have hBridge7 : q11EdgeS002G006082F01LogH0 = N3.frac (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948) (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173) := rfl
  have hBridge8 : q11EdgeS002G006082F01LogP6 = N3.frac (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625) (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (65263079221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65263079220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (133982555957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133982555956 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3456397515 : Int) * 1 < (0 : Int) * 133982555957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3456397514 rfl
  have hBridge16 : q11EdgeS002G006082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082F01LogY) = N3.frac (3456397515) (133982555957) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3456397515) (133982555957))
  have hInt18 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3456397515 : Int) * (143571976558019681281103639554477526512068318145204136123359114319500549795924784465506491541679795062747405733948 : Int) * (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) = (-496241822998777479701098636213551829759659552347312985264500176186522616355768182153487240581030562580589402251514618339220 : Int) * 133982555957 * 143540121648968917113316967946853882355011291252426475007179302959772494449027199496562245704606975582701117727173 := rfl
  have hBridge22 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0) = N3.frac (-496241822998777479701098636213551829759659552347312985264500176186522616355768182153487240581030562580589402251514618339220) (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-496241822998777479701098636213551829759659552347312985264500176186522616355768182153487240581030562580589402251514618339220 : Int) * (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) = (-992483645997554959402197272427103659519319104694625970529000352373045232711536364306974481162061125161178804503029236678440 : Int) * 1 * 19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) = N3.frac (-992483645997554959402197272427103659519319104694625970529000352373045232711536364306974481162061125161178804503029236678440) (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4483605159124389431099844161237584771167459521698131272251326688431256345246882960054034007277379274506089669671546932491436553738930854245642757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3456397515 : Int) * (2907262260449220732832974857044436970478434532727819901530716243080459313449706441084736086716209097673203369140625 : Int) * (4483605159124389431099844161237584771167459521698131272251326688431256345246882960054034007277379274506089669671546932491436553738930854245642757 : Int) = (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 133982555957 * 33464096330296501981217567952875448899042527777697866628938881815895707074959805694983947404031380121449832729671836831261269097472401 := rfl
  have hBridge32 : ((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) = N3.frac (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875) (4483605159124389431099844161237584771167459521698131272251326688431256345246882960054034007277379274506089669671546932491436553738930854245642757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (133982555957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3456397515 : Int) * (-3456397515 : Int) * (17951325300770636185849 : Int) = (11946683781698175225 : Int) * 133982555957 * 133982555957 := rfl
  have hBridge37 : (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) = N3.frac (11946683781698175225) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082F01LogY ^ 2) = (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogY) := pow_two q11EdgeS002G006082F01LogY
  have hBridge39 : (q11EdgeS002G006082F01LogY ^ 2) = N3.frac (11946683781698175225) (17951325300770636185849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17951325300770636185849 - (11946683781698175225 : Int) * 1) * (17951325300770636185849 : Int) = (17939378616988938010624 : Int) * 1 * 17951325300770636185849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2)) = N3.frac (17939378616988938010624) (17951325300770636185849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4483605159124389431099844161237584771167459521698131272251326688431256345246882960054034007277379274506089669671546932491436553738930854245642757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17951325300770636185849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4480621300710562450862809178336714927456669733820617642979893067614845273329963516091386314527675341182116977028402305227630828100290810931576832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17939378616988938010624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 17951325300770636185849 * (4480621300710562450862809178336714927456669733820617642979893067614845273329963516091386314527675341182116977028402305227630828100290810931576832 : Int) = (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 4483605159124389431099844161237584771167459521698131272251326688431256345246882960054034007277379274506089669671546932491436553738930854245642757 * (17939378616988938010624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))) = N3.frac (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875) (4480621300710562450862809178336714927456669733820617642979893067614845273329963516091386314527675341182116977028402305227630828100290810931576832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4480621300710562450862809178336714927456669733820617642979893067614845273329963516091386314527675341182116977028402305227630828100290810931576832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * (2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 : Int) = (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 1 * 4480621300710562450862809178336714927456669733820617642979893067614845273329963516091386314527675341182116977028402305227630828100290810931576832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2)))) = N3.frac (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875) (2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G006082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G006082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1044209267537 : Int) * 68719476736 - (65263079221 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044209267536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (65263079221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1044209267536 : Int) = (1 : Int) * 1099511627776 * (65263079221 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) / q11EdgeS002G006082F01LogDown) = N3.frac (1) (1044209267536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-992483645997554959402197272427103659519319104694625970529000352373045232711536364306974481162061125161178804503029236678440 : Int) * 2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 - (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561) * (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) = (-8902269948359878115490847438995999569640417160228984169237823447728911643625046798700733318931468820899294675878103398913184910624183716632982655 : Int) * 19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 * 2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) = N3.frac (-8902269948359878115490847438995999569640417160228984169237823447728911643625046798700733318931468820899294675878103398913184910624183716632982655) (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8902269948359878115490847438995999569640417160228984169237823447728911643625046798700733318931468820899294675878103398913184910624183716632982655 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) * (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Int) = (223817898464332462686771052114014645928296597897846966548503943533762276583862203195046615159890818923054319931344325894676836720550433117127209015030955725828213 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogK : Rat) * L2.lo)) = N3.frac (223817898464332462686771052114014645928296597897846966548503943533762276583862203195046615159890818923054319931344325894676836720550433117127209015030955725828213) (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-992483645997554959402197272427103659519319104694625970529000352373045232711536364306974481162061125161178804503029236678440 : Int) * 2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 + (10048654052469969324650373205945872189335789480010622879018312318753435516066171420444775714556729635418052407187283935546875 : Int) * 19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561) * (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) = (-8902269948359878113943354714915624293644259686513319852080111867807275720256226701612704249457278422150799215836367035058804839917341990558763905 : Int) * 19231872380907565048488685567816925694732995269595054799677662935539973957506258640763153314251086998701785187087401131919561 * 2240310650355281225431404589168357463728334866910308821489946533807422636664981758045693157263837670591058488514201152613815414050145405465788416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) = N3.frac (-8902269948359878113943354714915624293644259686513319852080111867807275720256226701612704249457278422150799215836367035058804839917341990558763905) (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044209267536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8902269948359878113943354714915624293644259686513319852080111867807275720256226701612704249457278422150799215836367035058804839917341990558763905 : Int) * 1044209267536 + (1 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) * (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) = (-8902269948194677588109667421551121176164657914565039263810044940751388932956515613116342100302488110217714357052617111388089581206886198163409793 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 * 1044209267536 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) / q11EdgeS002G006082F01LogDown)) = N3.frac (-8902269948194677588109667421551121176164657914565039263810044940751388932956515613116342100302488110217714357052617111388089581206886198163409793) (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8902269948194677588109667421551121176164657914565039263810044940751388932956515613116342100302488110217714357052617111388089581206886198163409793 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032) * (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Int) = (223817898464411236437110176649458097338069772116562538430873989026881467671435938774535883172281811608448441965065652860994557774570204441988081288250753234489227 : Int) * 172503920077356654358218153365963524707081784752093779254725883103171543023203595369518373109315500635511503615593488751263786881861196220865708032 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) / q11EdgeS002G006082F01LogDown)) + ((q11EdgeS002G006082F01LogK : Rat) * L2.hi)) = N3.frac (223817898464411236437110176649458097338069772116562538430873989026881467671435938774535883172281811608448441965065652860994557774570204441988081288250753234489227) (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991751933981 : Int) * 82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 ≤ (223817898464332462686771052114014645928296597897846966548503943533762276583862203195046615159890818923054319931344325894676836720550433117127209015030955725828213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69499200212197113218377390336686972007375658161654744761712415535099870342781798084643688849028594969959932401270331300297009539549020901971781134366041375244288 rfl
  have hInt115 : (223817898464332462686771052114014645928296597897846966548503943533762276583862203195046615159890818923054319931344325894676836720550433117127209015030955725828213 : Int) * 1099511627776 < ((2991751933981 : Int)+1) * 82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12757078816388632763896738274860271448073343509227375015359481543972864024209052063327642322634451216254277925684266531078010908115810364844218865633958624755711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogK : Rat) * L2.lo))) = N3.frac (2991751933981) 1099511627776 := root129_rdn_cert (2991751933981 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991751933983 : Int)-1) * 82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 < (223817898464411236437110176649458097338069772116562538430873989026881467671435938774535883172281811608448441965065652860994557774570204441988081288250753234489227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73855575645002417220312327284404508710322140834197741907294918738616909405042658963420862955566126183069497577037134368907186576949959494280752511347002705969151 rfl
  have hInt119 : (223817898464411236437110176649458097338069772116562538430873989026881467671435938774535883172281811608448441965065652860994557774570204441988081288250753234489227 : Int) * 1099511627776 ≤ (2991751933983 : Int) * 82256279028585745982274128611547243455449001670882119777071897079072734366990850147971331171663046186214210326954597831375020447664831266816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8400703383583328761961801327142734745126860836684377869776978340455824961948191184550468216096920003144712749917463462467833870714871772535247488652997294030848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) / q11EdgeS002G006082F01LogDown)) + ((q11EdgeS002G006082F01LogK : Rat) * L2.hi))) = N3.frac (2991751933983) 1099511627776 := root129_rup_cert (2991751933983 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082F01LogPositive.lo = N3.frac (2991751933981) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082F01LogPositive.hi = N3.frac (2991751933983) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991751933981 : Int) * 1099511627776 = (2991751933981 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogK : Rat) * L2.lo))) = q11EdgeS002G006082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991751933983 : Int) * 1099511627776 = (2991751933983 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082F01LogY * q11EdgeS002G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F01LogY) * q11EdgeS002G006082F01LogP6) / ((1 : Rat) - (q11EdgeS002G006082F01LogY ^ 2))))) + ((q11EdgeS002G006082F01LogUp - q11EdgeS002G006082F01LogDown) / q11EdgeS002G006082F01LogDown)) + ((q11EdgeS002G006082F01LogK : Rat) * L2.hi))) = q11EdgeS002G006082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082F01LogValue : QI := ⟨((2991751933981 : Rat) / 1099511627776), ((2991751933983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082F01LogValue_exact : logI q11EdgeS002G006082F01LogArgument = q11EdgeS002G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082F01LogArgument q11EdgeS002G006082F01LogK q11EdgeS002G006082F01LogPositive q11EdgeS002G006082F01LogValue q11EdgeS002G006082F01LogK_exact q11EdgeS002G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01LogArgument = N3.frac (23952658780544603713103452725459817857927961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (23952658780544603713103452725459817857927961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23952658780544603713103452725459817857927960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F01LogPositive.lo = N3.frac (2991751933981) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082F01LogPositive.hi = N3.frac (2991751933983) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082F01LogValue.lo = N3.frac (2991751933981) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082F01LogValue.hi = N3.frac (2991751933983) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2991751933981 : Int) * 1099511627776 = (2991751933981 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082F01LogPositive.lo = q11EdgeS002G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2991751933983 : Int) * 1099511627776 = (2991751933983 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082F01LogPositive.hi = q11EdgeS002G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082F01AtanMagnitude : Rat := ((4890448472347917166469 : Rat) / 190190745975000000000)
def q11EdgeS002G006082F01AtanReduced : Rat := ((190190745975000000000 : Rat) / 4890448472347917166469)
def q11EdgeS002G006082F01AtanRatio : Rat := ((190190745975000000000 : Rat) / 4890448472347917166469)
def q11EdgeS002G006082F01AtanDown : Rat := ((2672517381 : Rat) / 68719476736)
def q11EdgeS002G006082F01AtanUp : Rat := ((42760278097 : Rat) / 1099511627776)
def q11EdgeS002G006082F01AtanIndex : Nat := 0
theorem q11EdgeS002G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082F01AtanArgument = q11EdgeS002G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082F01AtanArgument = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (4890448472347917166469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890448472347917166469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082F01AtanMagnitude = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4890448472347917166469 : Int) * 190190745975000000000 = (4890448472347917166469 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082F01AtanArgument = q11EdgeS002G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082F01AtanMagnitude = q11EdgeS002G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G006082F01AtanMagnitude = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (4890448472347917166469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4700257726372917166468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (4890448472347917166469 : Int) = (190190745975000000000 : Int) * 1 * (4890448472347917166469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082F01AtanMagnitude) = N3.frac (190190745975000000000) (4890448472347917166469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082F01AtanReduced = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hInt14 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 4890448472347917166469 = (190190745975000000000 : Int) * 4890448472347917166469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082F01AtanMagnitude) = q11EdgeS002G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082F01AtanIndex_exact : atIdx q11EdgeS002G006082F01AtanReduced = q11EdgeS002G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G006082F01AtanReduced = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4890448472347917166469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890448472347917166468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 4890448472347917166469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3368922504547917166468 rfl
  have hBridge13 : q11EdgeS002G006082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082F01AtanIndex]
theorem q11EdgeS002G006082F01AtanRatio_exact : (q11EdgeS002G006082F01AtanReduced - (q11EdgeS002G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082F01AtanReduced * ((q11EdgeS002G006082F01AtanIndex : Rat) / 4)) = q11EdgeS002G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G006082F01AtanReduced = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 4890448472347917166469) * (4890448472347917166469 : Int) = (190190745975000000000 : Int) * 4890448472347917166469 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082F01AtanReduced - ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (4890448472347917166469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4890448472347917166469 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082F01AtanReduced * ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082F01AtanReduced * ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (4890448472347917166469 : Int) = (190190745975000000000 : Int) * 4890448472347917166469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F01AtanReduced - ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F01AtanReduced * ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (4890448472347917166469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082F01AtanRatio = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hInt35 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4890448472347917166469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 4890448472347917166469 = (190190745975000000000 : Int) * 4890448472347917166469 := rfl
  have hBridge38 : ((q11EdgeS002G006082F01AtanReduced - ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F01AtanReduced * ((q11EdgeS002G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082F01AtanDown_exact : rdn q11EdgeS002G006082F01AtanRatio = q11EdgeS002G006082F01AtanDown := by
  have hBridge1 : q11EdgeS002G006082F01AtanRatio = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hInt2 : 0 < (4890448472347917166469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42760278096 : Int) * 4890448472347917166469 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3148666097013233636976 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((42760278096 : Int)+1) * 4890448472347917166469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1741782375334683529492 rfl
  have hBridge5 : (rdn q11EdgeS002G006082F01AtanRatio) = N3.frac (42760278096) 1099511627776 := root129_rdn_cert (42760278096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42760278096 : Int) * 68719476736 = (2672517381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082F01AtanRatio) = q11EdgeS002G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082F01AtanUp_exact : rup q11EdgeS002G006082F01AtanRatio = q11EdgeS002G006082F01AtanUp := by
  have hBridge1 : q11EdgeS002G006082F01AtanRatio = N3.frac (190190745975000000000) (4890448472347917166469) := rfl
  have hInt2 : 0 < (4890448472347917166469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42760278097 : Int)-1) * 4890448472347917166469 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3148666097013233636975 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (42760278097 : Int) * 4890448472347917166469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1741782375334683529493 rfl
  have hBridge5 : (rup q11EdgeS002G006082F01AtanRatio) = N3.frac (42760278097) 1099511627776 := root129_rup_cert (42760278097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F01AtanUp = N3.frac (42760278097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42760278097 : Int) * 1099511627776 = (42760278097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082F01AtanRatio) = q11EdgeS002G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082F01AtanH0 : Rat := ((903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277 : Rat) / (385 * 2 ^ 360))
def q11EdgeS002G006082F01AtanH1 : Rat := ((191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS002G006082F01AtanH2 : Rat := ((8100296367042449290692180948559519155746600901057038222714733292997 : Rat) / (385 * 2 ^ 216))
def q11EdgeS002G006082F01AtanH3 : Rat := ((245019985737149632063539000737755710918245655 : Rat) / (77 * 2 ^ 144))
def q11EdgeS002G006082F01AtanH4 : Rat := ((51881750169200373458207 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F01AtanP1 : Rat := ((7142349151747099161 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G006082F01AtanP2 : Rat := ((51013151405462506918120481778366903921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G006082F01AtanP3 : Rat := ((364353738668751475663956459280914334020186622940546710281 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G006082F01AtanP4 : Rat := ((2602341616316641344905094062632058352762112105480326102713649121563245174241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G006082F01AtanP5 : Rat := ((18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G006082F01AtanP6 : Rat := ((132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G006082F01AtanH6_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 6 0 = q11EdgeS002G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082F01AtanH5_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 5 1 = q11EdgeS002G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7142349151747099161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH6)) = q11EdgeS002G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 5 0 q11EdgeS002G006082F01AtanH6 q11EdgeS002G006082F01AtanH5 q11EdgeS002G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32c5b103b98617ae : q11EdgeS002G006082F01AtanH4 = N3.frac (51881750169200373458207) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanH4_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 4 2 = q11EdgeS002G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH4 = N3.frac (51881750169200373458207) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_32c5b103b98617ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7142349151747099161 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-7142349151747099161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH5) = N3.frac (-7142349151747099161) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-7142349151747099161 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51881750169200373458207 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH5)) = N3.frac (51881750169200373458207) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51881750169200373458207 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51881750169200373458207 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH5)) = q11EdgeS002G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 4 1 q11EdgeS002G006082F01AtanH5 q11EdgeS002G006082F01AtanH4 q11EdgeS002G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80c11a1afcaea892 : q11EdgeS002G006082F01AtanH3 = N3.frac (245019985737149632063539000737755710918245655) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanH3_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 3 3 = q11EdgeS002G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH3 = N3.frac (245019985737149632063539000737755710918245655) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_80c11a1afcaea892
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH4 = N3.frac (51881750169200373458207) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_32c5b103b98617ae
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7142349151747099161 : Int) * (51881750169200373458207 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-41173063812460356193414323053752235362703 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH4) = N3.frac (-41173063812460356193414323053752235362703) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-41173063812460356193414323053752235362703 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245019985737149632063539000737755710918245655 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH4)) = N3.frac (245019985737149632063539000737755710918245655) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245019985737149632063539000737755710918245655 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245019985737149632063539000737755710918245655 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH4)) = q11EdgeS002G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 3 2 q11EdgeS002G006082F01AtanH4 q11EdgeS002G006082F01AtanH3 q11EdgeS002G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39496b80992e54a4 : q11EdgeS002G006082F01AtanH2 = N3.frac (8100296367042449290692180948559519155746600901057038222714733292997) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanH2_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 2 4 = q11EdgeS002G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH2 = N3.frac (8100296367042449290692180948559519155746600901057038222714733292997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_39496b80992e54a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH3 = N3.frac (245019985737149632063539000737755710918245655) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_80c11a1afcaea892
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7142349151747099161 : Int) * (245019985737149632063539000737755710918245655 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-1750018287290817009501436616620826561664288957048668773442395455 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH3) = N3.frac (-1750018287290817009501436616620826561664288957048668773442395455) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-1750018287290817009501436616620826561664288957048668773442395455 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8100296367042449290692180948559519155746600901057038222714733292997 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH3)) = N3.frac (8100296367042449290692180948559519155746600901057038222714733292997) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8100296367042449290692180948559519155746600901057038222714733292997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8100296367042449290692180948559519155746600901057038222714733292997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH3)) = q11EdgeS002G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 2 3 q11EdgeS002G006082F01AtanH3 q11EdgeS002G006082F01AtanH2 q11EdgeS002G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_457ef26ae06c559d : q11EdgeS002G006082F01AtanH1 = N3.frac (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanH1_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 1 5 = q11EdgeS002G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH1 = N3.frac (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_457ef26ae06c559d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH2 = N3.frac (8100296367042449290692180948559519155746600901057038222714733292997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_39496b80992e54a4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7142349151747099161 : Int) * (8100296367042449290692180948559519155746600901057038222714733292997 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-57855144886045746692004612716743629810943972636622285814362681519763665581083825875517 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH2) = N3.frac (-57855144886045746692004612716743629810943972636622285814362681519763665581083825875517) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-57855144886045746692004612716743629810943972636622285814362681519763665581083825875517 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH2)) = N3.frac (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH2)) = q11EdgeS002G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 1 4 q11EdgeS002G006082F01AtanH2 q11EdgeS002G006082F01AtanH1 q11EdgeS002G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab7f80285c43244b : q11EdgeS002G006082F01AtanH0 = N3.frac (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanH0_exact : hsum (-q11EdgeS002G006082F01AtanDown ^ 2) 0 6 = q11EdgeS002G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge8 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (-7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F01AtanH0 = N3.frac (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ab7f80285c43244b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F01AtanH1 = N3.frac (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_457ef26ae06c559d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7142349151747099161 : Int) * (191295880583109719989746151698375792549242786139069004357135543059307115353082098102600009 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-455433990138496028465002872621231942843290539649834469303467743079295808857744235912673913143438172547497483 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH1) = N3.frac (-455433990138496028465002872621231942843290539649834469303467743079295808857744235912673913143438172547497483) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-455433990138496028465002872621231942843290539649834469303467743079295808857744235912673913143438172547497483 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH1)) = N3.frac (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F01AtanDown ^ 2)) * q11EdgeS002G006082F01AtanH1)) = q11EdgeS002G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F01AtanDown ^ 2) 0 5 q11EdgeS002G006082F01AtanH1 q11EdgeS002G006082F01AtanH0 q11EdgeS002G006082F01AtanH1_exact hBridge33
theorem q11EdgeS002G006082F01AtanP0_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56e428432584e4ce : q11EdgeS002G006082F01AtanP1 = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP1_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP1 = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_56e428432584e4ce
  have hBridge2 : q11EdgeS002G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP0 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7142349151747099161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (7142349151747099161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP0 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 0 q11EdgeS002G006082F01AtanP0 q11EdgeS002G006082F01AtanP1 q11EdgeS002G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4bb86738621ce52 : q11EdgeS002G006082F01AtanP2 = N3.frac (51013151405462506918120481778366903921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP2_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP2 = N3.frac (51013151405462506918120481778366903921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d4bb86738621ce52
  have hBridge2 : q11EdgeS002G006082F01AtanP1 = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_56e428432584e4ce
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7142349151747099161 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (51013151405462506918120481778366903921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP1 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (51013151405462506918120481778366903921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51013151405462506918120481778366903921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (51013151405462506918120481778366903921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP1 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 1 q11EdgeS002G006082F01AtanP1 q11EdgeS002G006082F01AtanP2 q11EdgeS002G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56e9d7194215878f : q11EdgeS002G006082F01AtanP3 = N3.frac (364353738668751475663956459280914334020186622940546710281) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP3_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP3 = N3.frac (364353738668751475663956459280914334020186622940546710281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56e9d7194215878f
  have hBridge2 : q11EdgeS002G006082F01AtanP2 = N3.frac (51013151405462506918120481778366903921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d4bb86738621ce52
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51013151405462506918120481778366903921 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (364353738668751475663956459280914334020186622940546710281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP2 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (364353738668751475663956459280914334020186622940546710281) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364353738668751475663956459280914334020186622940546710281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (364353738668751475663956459280914334020186622940546710281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP2 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 2 q11EdgeS002G006082F01AtanP2 q11EdgeS002G006082F01AtanP3 q11EdgeS002G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e790e96f59b6a61 : q11EdgeS002G006082F01AtanP4 = N3.frac (2602341616316641344905094062632058352762112105480326102713649121563245174241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP4_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP4 = N3.frac (2602341616316641344905094062632058352762112105480326102713649121563245174241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4e790e96f59b6a61
  have hBridge2 : q11EdgeS002G006082F01AtanP3 = N3.frac (364353738668751475663956459280914334020186622940546710281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56e9d7194215878f
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364353738668751475663956459280914334020186622940546710281 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2602341616316641344905094062632058352762112105480326102713649121563245174241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP3 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (2602341616316641344905094062632058352762112105480326102713649121563245174241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2602341616316641344905094062632058352762112105480326102713649121563245174241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2602341616316641344905094062632058352762112105480326102713649121563245174241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP3 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 3 q11EdgeS002G006082F01AtanP3 q11EdgeS002G006082F01AtanP4 q11EdgeS002G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62f84deb895a4595 : q11EdgeS002G006082F01AtanP5 = N3.frac (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP5_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP5 = N3.frac (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_62f84deb895a4595
  have hBridge2 : q11EdgeS002G006082F01AtanP4 = N3.frac (2602341616316641344905094062632058352762112105480326102713649121563245174241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4e790e96f59b6a61
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2602341616316641344905094062632058352762112105480326102713649121563245174241 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP4 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP4 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 4 q11EdgeS002G006082F01AtanP4 q11EdgeS002G006082F01AtanP5 q11EdgeS002G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d331af6d23d75492 : q11EdgeS002G006082F01AtanP6 = N3.frac (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanP6_exact : (q11EdgeS002G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G006082F01AtanP6 = N3.frac (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d331af6d23d75492
  have hBridge2 : q11EdgeS002G006082F01AtanP5 = N3.frac (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_62f84deb895a4595
  have hBridge3 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2672517381 : Int) * (2672517381 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7142349151747099161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F01AtanDown ^ 2) = (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanDown) := pow_two q11EdgeS002G006082F01AtanDown
  have hBridge10 : (q11EdgeS002G006082F01AtanDown ^ 2) = N3.frac (7142349151747099161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18586832435855338295139943412931730200051422148595845573512265732852907045013340897503749911801 : Int) * (7142349151747099161 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F01AtanP5 * (q11EdgeS002G006082F01AtanDown ^ 2)) = N3.frac (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F01AtanP5 * (q11EdgeS002G006082F01AtanDown ^ 2)) = q11EdgeS002G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F01AtanDown ^ 2) 5 q11EdgeS002G006082F01AtanP5 q11EdgeS002G006082F01AtanP6 q11EdgeS002G006082F01AtanP5_exact hBridge19
def q11EdgeS002G006082F01AtanSeries : QI := ⟨((148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Rat) / (5005 * 2 ^ 468)), ((148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS002G006082F01AtanShifted : QI := ⟨((148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Rat) / (5005 * 2 ^ 468)), ((148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS002G006082F01AtanPositive : QI := ⟨((111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Rat) / (95462799072265625 * 2 ^ 468)), ((111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS002G006082F01AtanValue : QI := ⟨((210546260769 : Rat) / 137438953472), ((842185043077 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3271fb92894f9753 : q11EdgeS002G006082F01AtanSeries.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1ba33c2a85ecd90 : q11EdgeS002G006082F01AtanSeries.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanSeries_exact : atser q11EdgeS002G006082F01AtanRatio = q11EdgeS002G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082F01AtanRatio q11EdgeS002G006082F01AtanDown q11EdgeS002G006082F01AtanUp q11EdgeS002G006082F01AtanH0 q11EdgeS002G006082F01AtanP6 q11EdgeS002G006082F01AtanSeries
    q11EdgeS002G006082F01AtanDown_exact q11EdgeS002G006082F01AtanUp_exact q11EdgeS002G006082F01AtanH0_exact q11EdgeS002G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01AtanDown = N3.frac (2672517381) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G006082F01AtanUp = N3.frac (42760278097) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082F01AtanH0 = N3.frac (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ab7f80285c43244b
  have hBridge7 : q11EdgeS002G006082F01AtanP6 = N3.frac (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d331af6d23d75492
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2672517381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672517381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2672517381 : Int) * (903733460377787296708985026891273523596794490790053315753003556296821178860266506497611440464992512494747468277 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (2415243380650911376775766583235680889037546912521461908266583107158066595552972008907016009627139211677072280176028622537 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) = N3.frac (2415243380650911376775766583235680889037546912521461908266583107158066595552972008907016009627139211677072280176028622537) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2672517381 : Int) * (132753646881896844349585671819211207716687107322102913118175212801184930993056411132699942420200235784411351098961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) = N3.frac (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat)) = N3.frac (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2415243380650911376775766583235680889037546912521461908266583107158066595552972008907016009627139211677072280176028622537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) - ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat))) = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2415243380650911376775766583235680889037546912521461908266583107158066595552972008907016009627139211677072280176028622537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (354786428683005770773319348085403842332847618056932400779056163214540425474228849065622493575684335634137504665666723541141 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (148273637053862269102913515341652323049412018354830240704834226040968273864941157744723362065745825380413405645228777890665766306380113090007061 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) + ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat))) = N3.frac (148273637053862269102913515341652323049412018354830240704834226040968273864941157744723362065745825380413405645228777890665766306380113090007061) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42760278097 : Int) * 68719476736 - (2672517381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G006082F01AtanUp - q11EdgeS002G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((148273637053862269102913515341652323049412018354830240704834226040968273864941157744723362065745825380413405645228777890665766306380113090007061 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) + ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F01AtanUp - q11EdgeS002G006082F01AtanDown)) = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082F01AtanSeries.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3271fb92894f9753
  have hBridge52 : q11EdgeS002G006082F01AtanSeries.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1ba33c2a85ecd90
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) - ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat))) = q11EdgeS002G006082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanH0) + ((q11EdgeS002G006082F01AtanDown * q11EdgeS002G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F01AtanUp - q11EdgeS002G006082F01AtanDown)) = q11EdgeS002G006082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d3b6f2c15434a39 : q11EdgeS002G006082F01AtanShifted.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_221c4951b62d01f6 : q11EdgeS002G006082F01AtanShifted.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanShifted_exact : atanS q11EdgeS002G006082F01AtanReduced = q11EdgeS002G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082F01AtanReduced q11EdgeS002G006082F01AtanRatio q11EdgeS002G006082F01AtanIndex q11EdgeS002G006082F01AtanSeries q11EdgeS002G006082F01AtanShifted
    q11EdgeS002G006082F01AtanIndex_exact q11EdgeS002G006082F01AtanRatio_exact q11EdgeS002G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01AtanSeries.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3271fb92894f9753
  have hBridge5 : q11EdgeS002G006082F01AtanSeries.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1ba33c2a85ecd90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082F01AtanSeries.lo) = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082F01AtanSeries.hi) = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082F01AtanShifted.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d3b6f2c15434a39
  have hBridge17 : q11EdgeS002G006082F01AtanShifted.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_221c4951b62d01f6
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082F01AtanSeries.lo) = q11EdgeS002G006082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082F01AtanSeries.hi) = q11EdgeS002G006082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b87ccd7ffcb6aaac : q11EdgeS002G006082F01AtanPositive.lo = N3.frac (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c568bb849286c10 : q11EdgeS002G006082F01AtanPositive.hi = N3.frac (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F01AtanPositive_exact : atanP q11EdgeS002G006082F01AtanMagnitude = q11EdgeS002G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082F01AtanMagnitude q11EdgeS002G006082F01AtanReduced q11EdgeS002G006082F01AtanShifted q11EdgeS002G006082F01AtanPositive
    q11EdgeS002G006082F01AtanReduced_exact q11EdgeS002G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01AtanMagnitude = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (4890448472347917166469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4700257726372917166468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082F01AtanShifted.lo = N3.frac (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d3b6f2c15434a39
  have hBridge24 : q11EdgeS002G006082F01AtanShifted.hi = N3.frac (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_221c4951b62d01f6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (148273637057331572057682184934699813797321051838755082595398216530650336440185202656115151126574593356051210292323138643381222525631117004984341 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F01AtanShifted.hi) = N3.frac (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (148273637053862268829727965255737879553956120329069282108541560137130325265067912069527234450589611599884085591951839452379887713816735963328491 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F01AtanShifted.lo) = N3.frac (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082F01AtanPositive.lo = N3.frac (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b87ccd7ffcb6aaac
  have hBridge46 : q11EdgeS002G006082F01AtanPositive.hi = N3.frac (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c568bb849286c10
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F01AtanShifted.hi) = q11EdgeS002G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F01AtanShifted.lo) = q11EdgeS002G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082F01AtanValue_exact : atanI q11EdgeS002G006082F01AtanArgument = q11EdgeS002G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082F01AtanArgument q11EdgeS002G006082F01AtanMagnitude q11EdgeS002G006082F01AtanPositive q11EdgeS002G006082F01AtanValue
    q11EdgeS002G006082F01AtanMagnitude_exact q11EdgeS002G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01AtanArgument = N3.frac (4890448472347917166469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (4890448472347917166469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890448472347917166469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F01AtanPositive.lo = N3.frac (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b87ccd7ffcb6aaac
  have hBridge10 : q11EdgeS002G006082F01AtanPositive.hi = N3.frac (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c568bb849286c10
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1684370086152 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16768928376565697818872738462308384658070950004951017691991119771024627685689427036649480156147568408689011505238120747695844725576644809736424389566621810688 rfl
  have hInt13 : (111457636200177989320509798131092728451761034714284046008955451317699206425935722649674935298172257367270275122933069086461980161476702846814145232548013540863 : Int) * 1099511627776 < ((1684370086152 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55987627925424551925114574707280869230728550199849520142186049166957365054461705088302244020300164503943316907549123663450968897447682255863575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS002G006082F01AtanPositive.lo) = N3.frac (1684370086152) 1099511627776 := root129_rdn_cert (1684370086152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1684370086154 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16768934505665323411516661138592949082216220849230969371024159209520459750858151391949249953568394865706490783285494399934147183606767363972273809290969481215 rfl
  have hInt17 : (111457636200244161028560085651962762979964097567777061409999955723201663918098805351561422652085739272939114949190431713255849636102406285393161351749560957441 : Int) * 1099511627776 ≤ (1684370086154 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55987621796324926332470652030996304806583279355569568463153009728461532989292980733002474222879338046925837629501750011212666439417559701627726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS002G006082F01AtanPositive.hi) = N3.frac (1684370086154) 1099511627776 := root129_rup_cert (1684370086154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082F01AtanValue.lo = N3.frac (210546260769) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G006082F01AtanValue.hi = N3.frac (842185043077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684370086152 : Int) * 137438953472 = (210546260769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082F01AtanPositive.lo) = q11EdgeS002G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684370086154 : Int) * 549755813888 = (842185043077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082F01AtanPositive.hi) = q11EdgeS002G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082F01 : EV := ⟨⟨((1799058725239 : Rat) / 1099511627776), ((449764681311 : Rat) / 274877906944)⟩, ⟨((2991751933981 : Rat) / 2199023255552), ((2991751933983 : Rat) / 2199023255552)⟩, ⟨((210546260769 : Rat) / 137438953472), ((842185043077 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082F01AtU_exact : edge q11EdgeS002G006082F01U q11EdgeS002G006082Y = q11EdgeS002G006082F01 := by
  refine q11Edge082_exact q11EdgeS002G006082F01U q11EdgeS002G006082Y q11EdgeS002G006082F01LogArgument q11EdgeS002G006082F01AtanArgument q11EdgeS002G006082F01LogValue q11EdgeS002G006082F01AtanValue q11EdgeS002G006082F01
    q11EdgeS002G006082F01LogArgument_exact q11EdgeS002G006082F01AtanArgument_exact q11EdgeS002G006082F01LogValue_exact q11EdgeS002G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F01U = N3.frac (4890448472347917166469) (1255518204436151405000) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (1255518204436151405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255518204436151404999 rfl
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (4890448472347917166469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890448472347917166469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082F01LogValue.lo = N3.frac (2991751933981) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082F01LogValue.hi = N3.frac (2991751933983) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2991751933981 : Int) * (2199023255552 : Int) = (2991751933981 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) = N3.frac (2991751933981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2991751933983 : Int) * (2199023255552 : Int) = (2991751933983 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) = N3.frac (2991751933983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082F01AtanValue.lo = N3.frac (210546260769) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G006082F01AtanValue.hi = N3.frac (842185043077) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2991751933981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792728678429 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (792728678429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4890448472347917166469 : Int) * (792728678429 : Int) * (2760913729323987151144678850560000 : Int) = (3876798754409486326065732762397201 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (3876798754409486326065732762397201) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (210546260769 : Int) * (539240962758591240457945088 : Int) = (125137344993446834858671875 : Int) * 251103640887230281 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.lo) = N3.frac (125137344993446834858671875) (539240962758591240457945088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3876798754409486326065732762397201 : Int) * 539240962758591240457945088 + (125137344993446834858671875 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (4517501960775934120542132762397201 : Int) * 2760913729323987151144678850560000 * 539240962758591240457945088 := rfl
  have hBridge57 : ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.lo)) = N3.frac (4517501960775934120542132762397201) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2991751933983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792728678431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (792728678431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4890448472347917166469 : Int) * (792728678431 : Int) * (2760913729323987151144678850560000 : Int) = (3876798754419267223010428596730139 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (3876798754419267223010428596730139) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (842185043077 : Int) * (2156963851034364961831780352 : Int) = (500549379974381685515859375 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.hi) = N3.frac (500549379974381685515859375) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3876798754419267223010428596730139 : Int) * 2156963851034364961831780352 + (500549379974381685515859375 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (4517501960786475780470728596730139 : Int) * 2760913729323987151144678850560000 * 2156963851034364961831780352 := rfl
  have hBridge77 : ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.hi)) = N3.frac (4517501960786475780470728596730139) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1799058725239 : Int) * 2760913729323987151144678850560000 ≤ (4517501960775934120542132762397201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553211521058240627528534092414976 rfl
  have hInt80 : (4517501960775934120542132762397201 : Int) * 1099511627776 < ((1799058725239 : Int)+1) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207702208265746523616144758145023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.lo))) = N3.frac (1799058725239) 1099511627776 := root129_rdn_cert (1799058725239 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1799058725244 : Int)-1) * 2760913729323987151144678850560000 < (4517501960786475780470728596730139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100234271313729760371306202660863 rfl
  have hInt84 : (4517501960786475780470728596730139 : Int) * 1099511627776 ≤ (1799058725244 : Int) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 660679458010257390773372647899136 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.hi))) = N3.frac (1799058725244) 1099511627776 := root129_rup_cert (1799058725244 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082F01.g.lo = N3.frac (1799058725239) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1799058725239 : Int) * 1099511627776 = (1799058725239 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.lo))) = q11EdgeS002G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082F01.g.hi = N3.frac (449764681311) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1799058725244 : Int) * 274877906944 = (449764681311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F01AtanValue.hi))) = q11EdgeS002G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082F01.l.lo = N3.frac (2991751933981) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2991751933981 : Int) * 2199023255552 = (2991751933981 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.lo) = q11EdgeS002G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082F01.l.hi = N3.frac (2991751933983) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2991751933983 : Int) * 2199023255552 = (2991751933983 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F01LogValue.hi) = q11EdgeS002G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082F01.a.lo = N3.frac (210546260769) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210546260769 : Int) * 137438953472 = (210546260769 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G006082F01AtanValue.lo = q11EdgeS002G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082F01.a.hi = N3.frac (842185043077) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842185043077 : Int) * 549755813888 = (842185043077 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082F01AtanValue.hi = q11EdgeS002G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082F01_exact : edge (q11EdgeS002G006082X + frequencyEdge 1) q11EdgeS002G006082Y = q11EdgeS002G006082F01 := by
  rw [q11EdgeS002G006082F01U_exact]
  exact q11EdgeS002G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
