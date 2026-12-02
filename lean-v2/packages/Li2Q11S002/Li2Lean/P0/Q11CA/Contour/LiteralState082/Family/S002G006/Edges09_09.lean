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
def q11EdgeS002G006082F00U : Rat := ((3634930267911765761469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082F00LogArgument : Rat := ((13248890572435628194087882768233145405037961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082F00AtanArgument : Rat := ((1211643422637255253823 : Rat) / 63396915325000000000)
theorem q11EdgeS002G006082F00U_exact : q11EdgeS002G006082X + frequencyEdge 0 = q11EdgeS002G006082F00U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 2 + (1 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (3634930267911765761469 : Int) * 1255518204436151405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G006082X + frequencyEdge 0) = N3.frac (3634930267911765761469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082F00U = N3.frac (3634930267911765761469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634930267911765761469 : Int) * 1255518204436151405000 = (3634930267911765761469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X + frequencyEdge 0) = q11EdgeS002G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082F00LogArgument_exact : q11EdgeS002G006082F00U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082F00LogArgument := by
  have hBridge1 : q11EdgeS002G006082F00U = N3.frac (3634930267911765761469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634930267911765761469 : Int) * (3634930267911765761469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (13212718052581101215387257768233145405037961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082F00U * q11EdgeS002G006082F00U) = N3.frac (13212718052581101215387257768233145405037961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00U ^ 2) = (q11EdgeS002G006082F00U * q11EdgeS002G006082F00U) := pow_two q11EdgeS002G006082F00U
  have hBridge8 : (q11EdgeS002G006082F00U ^ 2) = N3.frac (13212718052581101215387257768233145405037961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13212718052581101215387257768233145405037961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082F00U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082F00LogArgument = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 = (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082F00U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082F00AtanArgument_exact : q11EdgeS002G006082F00U / q11EdgeS002G006082Y = q11EdgeS002G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G006082F00U = N3.frac (3634930267911765761469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634930267911765761469 : Int) * 251103640887230281 * (63396915325000000000 : Int) = (1211643422637255253823 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082F00U / q11EdgeS002G006082Y) = N3.frac (1211643422637255253823) (63396915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082F00AtanArgument = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hInt10 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1211643422637255253823 : Int) * 63396915325000000000 = (1211643422637255253823 : Int) * 63396915325000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082F00U / q11EdgeS002G006082Y) = q11EdgeS002G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082F00LogK : Int := 3
def q11EdgeS002G006082F00LogDown : Rat := ((577581572345 : Rat) / 549755813888)
def q11EdgeS002G006082F00LogUp : Rat := ((1155163144691 : Rat) / 1099511627776)
def q11EdgeS002G006082F00LogY : Rat := ((27825758457 : Rat) / 1127337386233)
theorem q11EdgeS002G006082F00LogK_exact : logRed q11EdgeS002G006082F00LogArgument = q11EdgeS002G006082F00LogK := by
  have hBridge1 : q11EdgeS002G006082F00LogArgument = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-296704093209062509820815891814981403452359 : Int) * 13248890572435628194087882768233145405037961 + (2493773596899062479291897087920273310248034 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082F00LogArgument.num = (13248890572435628194087882768233145405037961 : Int) ∧ q11EdgeS002G006082F00LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-296704093209062509820815891814981403452359) (2493773596899062479291897087920273310248034) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13248890572435628194087882768233145405037961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13248890572435628194087882768233145405037961 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13248890572435628194087882768233145405037961 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12610607693364621388364650304667792200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13248890572435628194087882768233145405037961 : Int) * 1 * (12610607693364621388364650304667792200000000 : Int) = (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (13248890572435628194087882768233145405037961) (12610607693364621388364650304667792200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12610607693364621388364650304667792200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12610607693364621388364650304667792199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13248890572435628194087882768233145405037961 : Int) * 3 ≤ (4 : Int) * 12610607693364621388364650304667792200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10695759056151600971194952913971732584886117 rfl
  have hBridge42 : (q11EdgeS002G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12610607693364621388364650304667792200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12610607693364621388364650304667792199999999 rfl
  have hInt45 : (2 : Int) * 12610607693364621388364650304667792200000000 ≤ (13248890572435628194087882768233145405037961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14525456330577641805534347695363851815113883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13248890572435628194087882768233145405037961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G006082F00LogDown_exact : rdn (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK) = q11EdgeS002G006082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogArgument = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12610607693364621388364650304667792200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13248890572435628194087882768233145405037961 : Int) * 1 * (12610607693364621388364650304667792200000000 : Int) = (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK) = N3.frac (13248890572435628194087882768233145405037961) (12610607693364621388364650304667792200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12610607693364621388364650304667792200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155163144690 : Int) * 12610607693364621388364650304667792200000000 ≤ (13248890572435628194087882768233145405037961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5814702884144019725273224258329912182004736 rfl
  have hInt18 : (13248890572435628194087882768233145405037961 : Int) * 1099511627776 < ((1155163144690 : Int)+1) * 12610607693364621388364650304667792200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6795904809220601663091426046337880017995263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK)) = N3.frac (1155163144690) 1099511627776 := root129_rdn_cert (1155163144690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F00LogDown = N3.frac (577581572345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155163144690 : Int) * 549755813888 = (577581572345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK)) = q11EdgeS002G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F00LogUp_exact : rup (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK) = q11EdgeS002G006082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogArgument = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12610607693364621388364650304667792200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13248890572435628194087882768233145405037961 : Int) * 1 * (12610607693364621388364650304667792200000000 : Int) = (13248890572435628194087882768233145405037961 : Int) * 1576325961670577673545581288083474025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK) = N3.frac (13248890572435628194087882768233145405037961) (12610607693364621388364650304667792200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12610607693364621388364650304667792200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155163144691 : Int)-1) * 12610607693364621388364650304667792200000000 < (13248890572435628194087882768233145405037961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5814702884144019725273224258329912182004735 rfl
  have hInt18 : (13248890572435628194087882768233145405037961 : Int) * 1099511627776 ≤ (1155163144691 : Int) * 12610607693364621388364650304667792200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6795904809220601663091426046337880017995264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK)) = N3.frac (1155163144691) 1099511627776 := root129_rup_cert (1155163144691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F00LogUp = N3.frac (1155163144691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155163144691 : Int) * 1099511627776 = (1155163144691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082F00LogArgument / pow2z q11EdgeS002G006082F00LogK)) = q11EdgeS002G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F00LogY_exact : logCoordinate q11EdgeS002G006082F00LogDown = q11EdgeS002G006082F00LogY := by
  have hBridge1 : q11EdgeS002G006082F00LogDown = N3.frac (577581572345) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((577581572345 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (27825758457 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082F00LogDown - (1 : Rat)) = N3.frac (27825758457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((577581572345 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1127337386233 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082F00LogDown + (1 : Rat)) = N3.frac (1127337386233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27825758457 : Int) * 549755813888 * (1127337386233 : Int) = (27825758457 : Int) * 549755813888 * (1127337386233 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082F00LogDown - (1 : Rat)) / (q11EdgeS002G006082F00LogDown + (1 : Rat))) = N3.frac (27825758457) (1127337386233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082F00LogDown = ((q11EdgeS002G006082F00LogDown - (1 : Rat)) / (q11EdgeS002G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082F00LogDown = N3.frac (27825758457) (1127337386233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt23 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27825758457 : Int) * 1127337386233 = (27825758457 : Int) * 1127337386233 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082F00LogDown = q11EdgeS002G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082F00LogH0 : Rat := ((182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804 : Rat) / 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695)
def q11EdgeS002G006082F00LogH1 : Rat := ((143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223 : Rat) / 430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765)
def q11EdgeS002G006082F00LogH2 : Rat := ((22589425422329645568841493332874442933063700337746022298625053472890755744 : Rat) / 112897974096925116838934457500185442266767411534186236010636424923530016295)
def q11EdgeS002G006082F00LogH3 : Rat := ((17775186631013524370194991744706859647930441606871 : Rat) / 124367345460005388153991991918053366853948499011117)
def q11EdgeS002G006082F00LogH4 : Rat := ((13986753861888540160420820 : Rat) / 125818068657466569575098611)
def q11EdgeS002G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F00LogP1 : Rat := ((774272833707307020849 : Rat) / 1270889582398652217930289)
def q11EdgeS002G006082F00LogP2 : Rat := ((599498421017143111167373812176287720680801 : Rat) / 1615160330649420625376519375559134634466863623521)
def q11EdgeS002G006082F00LogP3 : Rat := ((464175341243999580423311481040622582612186627894231001381020049 : Rat) / 2052690438125911215253353772730644404850316573348840654738844089518727569)
def q11EdgeS002G006082F00LogP4 : Rat := ((359398356802047777152030020493367061088934985960001173893173157629656112590930001601 : Rat) / 2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441)
def q11EdgeS002G006082F00LogP5 : Rat := ((278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249 : Rat) / 3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449)
def q11EdgeS002G006082F00LogP6 : Rat := ((215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401 : Rat) / 4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761)
theorem q11EdgeS002G006082F00LogH6_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 6 0 = q11EdgeS002G006082F00LogH6 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082F00LogH5_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 5 1 = q11EdgeS002G006082F00LogH5 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1270889582398652217930289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH6)) = q11EdgeS002G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 5 0 q11EdgeS002G006082F00LogH6 q11EdgeS002G006082F00LogH5 q11EdgeS002G006082F00LogH6_exact hBridge32
theorem q11EdgeS002G006082F00LogH4_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 4 2 = q11EdgeS002G006082F00LogH4 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH4 = N3.frac (13986753861888540160420820) (125818068657466569575098611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13979785406385174397233179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (1 : Int) * (13979785406385174397233179 : Int) = (774272833707307020849 : Int) * 1270889582398652217930289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH5) = N3.frac (774272833707307020849) (13979785406385174397233179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13979785406385174397233179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125818068657466569575098611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13979785406385174397233179 + (774272833707307020849 : Int) * 9) * (125818068657466569575098611 : Int) = (13986753861888540160420820 : Int) * 9 * 13979785406385174397233179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH5)) = N3.frac (13986753861888540160420820) (125818068657466569575098611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125818068657466569575098611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125818068657466569575098611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13986753861888540160420820 : Int) * 125818068657466569575098611 = (13986753861888540160420820 : Int) * 125818068657466569575098611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH5)) = q11EdgeS002G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 4 1 q11EdgeS002G006082F00LogH5 q11EdgeS002G006082F00LogH4 q11EdgeS002G006082F00LogH5_exact hBridge32
theorem q11EdgeS002G006082F00LogH3_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 3 3 = q11EdgeS002G006082F00LogH3 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH3 = N3.frac (17775186631013524370194991744706859647930441606871) (124367345460005388153991991918053366853948499011117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH4 = N3.frac (13986753861888540160420820) (125818068657466569575098611) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125818068657466569575098611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17766763637143626879141713131150480979135499858731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (13986753861888540160420820 : Int) * (17766763637143626879141713131150480979135499858731 : Int) = (1203284838556784436182659079482666970705964020 : Int) * 1270889582398652217930289 * 125818068657466569575098611 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH4) = N3.frac (1203284838556784436182659079482666970705964020) (17766763637143626879141713131150480979135499858731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17766763637143626879141713131150480979135499858731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124367345460005388153991991918053366853948499011117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17766763637143626879141713131150480979135499858731 + (1203284838556784436182659079482666970705964020 : Int) * 7) * (124367345460005388153991991918053366853948499011117 : Int) = (17775186631013524370194991744706859647930441606871 : Int) * 7 * 17766763637143626879141713131150480979135499858731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH4)) = N3.frac (17775186631013524370194991744706859647930441606871) (124367345460005388153991991918053366853948499011117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124367345460005388153991991918053366853948499011117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124367345460005388153991991918053366853948499011117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17775186631013524370194991744706859647930441606871 : Int) * 124367345460005388153991991918053366853948499011117 = (17775186631013524370194991744706859647930441606871 : Int) * 124367345460005388153991991918053366853948499011117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH4)) = q11EdgeS002G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 3 2 q11EdgeS002G006082F00LogH4 q11EdgeS002G006082F00LogH3 q11EdgeS002G006082F00LogH4_exact hBridge32
theorem q11EdgeS002G006082F00LogH2_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 2 4 = q11EdgeS002G006082F00LogH2 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH2 = N3.frac (22589425422329645568841493332874442933063700337746022298625053472890755744) (112897974096925116838934457500185442266767411534186236010636424923530016295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH3 = N3.frac (17775186631013524370194991744706859647930441606871) (124367345460005388153991991918053366853948499011117) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124367345460005388153991991918053366853948499011117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22579594819385023367786891500037088453353482306837247202127284984706003259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (17775186631013524370194991744706859647930441606871 : Int) * (22579594819385023367786891500037088453353482306837247202127284984706003259 : Int) = (1966120588924440210920366567470895942043606181755019299553697636950497 : Int) * 1270889582398652217930289 * 124367345460005388153991991918053366853948499011117 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH3) = N3.frac (1966120588924440210920366567470895942043606181755019299553697636950497) (22579594819385023367786891500037088453353482306837247202127284984706003259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22579594819385023367786891500037088453353482306837247202127284984706003259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112897974096925116838934457500185442266767411534186236010636424923530016295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22579594819385023367786891500037088453353482306837247202127284984706003259 + (1966120588924440210920366567470895942043606181755019299553697636950497 : Int) * 5) * (112897974096925116838934457500185442266767411534186236010636424923530016295 : Int) = (22589425422329645568841493332874442933063700337746022298625053472890755744 : Int) * 5 * 22579594819385023367786891500037088453353482306837247202127284984706003259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH3)) = N3.frac (22589425422329645568841493332874442933063700337746022298625053472890755744) (112897974096925116838934457500185442266767411534186236010636424923530016295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112897974096925116838934457500185442266767411534186236010636424923530016295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112897974096925116838934457500185442266767411534186236010636424923530016295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22589425422329645568841493332874442933063700337746022298625053472890755744 : Int) * 112897974096925116838934457500185442266767411534186236010636424923530016295 = (22589425422329645568841493332874442933063700337746022298625053472890755744 : Int) * 112897974096925116838934457500185442266767411534186236010636424923530016295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH3)) = q11EdgeS002G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 2 3 q11EdgeS002G006082F00LogH3 q11EdgeS002G006082F00LogH2 q11EdgeS002G006082F00LogH3_exact hBridge32
theorem q11EdgeS002G006082F00LogH1_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 1 5 = q11EdgeS002G006082F00LogH1 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH1 = N3.frac (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223) (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH2 = N3.frac (22589425422329645568841493332874442933063700337746022298625053472890755744) (112897974096925116838934457500185442266767411534186236010636424923530016295) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112897974096925116838934457500185442266767411534186236010636424923530016295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (22589425422329645568841493332874442933063700337746022298625053472890755744 : Int) * (143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255 : Int) = (17490378433567055332631444819306657552651778734725416925872806292872023750201584381320774506656 : Int) * 1270889582398652217930289 * 112897974096925116838934457500185442266767411534186236010636424923530016295 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH2) = N3.frac (17490378433567055332631444819306657552651778734725416925872806292872023750201584381320774506656) (143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255 + (17490378433567055332631444819306657552651778734725416925872806292872023750201584381320774506656 : Int) * 3) * (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 : Int) = (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223 : Int) * 3 * 143480859153695016998310088153287065064013870140066273126074576410291470062423984257733691344059255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH2)) = N3.frac (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223) (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223 : Int) * 430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 = (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223 : Int) * 430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH2)) = q11EdgeS002G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 1 4 q11EdgeS002G006082F00LogH2 q11EdgeS002G006082F00LogH1 q11EdgeS002G006082F00LogH2_exact hBridge32
theorem q11EdgeS002G006082F00LogH0_exact : hsum (q11EdgeS002G006082F00LogY ^ 2) 0 6 = q11EdgeS002G006082F00LogH0 := by
  have hBridge1 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt2 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge6 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge8 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F00LogH0 = N3.frac (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804) (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F00LogH1 = N3.frac (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223) (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765) := rfl
  have hInt19 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (774272833707307020849 : Int) * (143533330288995718164307982487744985036671825476270449376852194829170086133674589010877653667579223 : Int) * (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) = (37044652791435851889064466236071537174334357407040642334971248534935089351867152279960335684029250704863805932606740109 : Int) * 1270889582398652217930289 * 430442577461085050994930264459861195192041610420198819378223729230874410187271952773201074032177765 := rfl
  have hBridge23 : ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH1) = N3.frac (37044652791435851889064466236071537174334357407040642334971248534935089351867152279960335684029250704863805932606740109) (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 + (37044652791435851889064466236071537174334357407040642334971248534935089351867152279960335684029250704863805932606740109 : Int) * 1) * (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) = (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804 : Int) * 1 * 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH1)) = N3.frac (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804) (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804 : Int) * 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 = (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804 : Int) * 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F00LogY ^ 2) * q11EdgeS002G006082F00LogH1)) = q11EdgeS002G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 0 5 q11EdgeS002G006082F00LogH1 q11EdgeS002G006082F00LogH0 q11EdgeS002G006082F00LogH1_exact hBridge32
theorem q11EdgeS002G006082F00LogP0_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F00LogP0 := by
  have hBridge1 : q11EdgeS002G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082F00LogP1_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F00LogP1 := by
  have hBridge1 : q11EdgeS002G006082F00LogP1 = N3.frac (774272833707307020849) (1270889582398652217930289) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (774272833707307020849 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP0 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (774272833707307020849 : Int) * 1270889582398652217930289 = (774272833707307020849 : Int) * 1270889582398652217930289 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP0 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 0 q11EdgeS002G006082F00LogP0 q11EdgeS002G006082F00LogP1 q11EdgeS002G006082F00LogP0_exact hBridge19
theorem q11EdgeS002G006082F00LogP2_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F00LogP2 := by
  have hBridge1 : q11EdgeS002G006082F00LogP2 = N3.frac (599498421017143111167373812176287720680801) (1615160330649420625376519375559134634466863623521) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP1 = N3.frac (774272833707307020849) (1270889582398652217930289) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1615160330649420625376519375559134634466863623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (774272833707307020849 : Int) * (774272833707307020849 : Int) * (1615160330649420625376519375559134634466863623521 : Int) = (599498421017143111167373812176287720680801 : Int) * 1270889582398652217930289 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP1 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (599498421017143111167373812176287720680801) (1615160330649420625376519375559134634466863623521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1615160330649420625376519375559134634466863623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1615160330649420625376519375559134634466863623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (599498421017143111167373812176287720680801 : Int) * 1615160330649420625376519375559134634466863623521 = (599498421017143111167373812176287720680801 : Int) * 1615160330649420625376519375559134634466863623521 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP1 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 1 q11EdgeS002G006082F00LogP1 q11EdgeS002G006082F00LogP2 q11EdgeS002G006082F00LogP1_exact hBridge19
theorem q11EdgeS002G006082F00LogP3_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F00LogP3 := by
  have hBridge1 : q11EdgeS002G006082F00LogP3 = N3.frac (464175341243999580423311481040622582612186627894231001381020049) (2052690438125911215253353772730644404850316573348840654738844089518727569) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP2 = N3.frac (599498421017143111167373812176287720680801) (1615160330649420625376519375559134634466863623521) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (1615160330649420625376519375559134634466863623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2052690438125911215253353772730644404850316573348840654738844089518727569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (599498421017143111167373812176287720680801 : Int) * (774272833707307020849 : Int) * (2052690438125911215253353772730644404850316573348840654738844089518727569 : Int) = (464175341243999580423311481040622582612186627894231001381020049 : Int) * 1615160330649420625376519375559134634466863623521 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP2 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (464175341243999580423311481040622582612186627894231001381020049) (2052690438125911215253353772730644404850316573348840654738844089518727569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2052690438125911215253353772730644404850316573348840654738844089518727569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2052690438125911215253353772730644404850316573348840654738844089518727569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464175341243999580423311481040622582612186627894231001381020049 : Int) * 2052690438125911215253353772730644404850316573348840654738844089518727569 = (464175341243999580423311481040622582612186627894231001381020049 : Int) * 2052690438125911215253353772730644404850316573348840654738844089518727569 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP2 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 2 q11EdgeS002G006082F00LogP2 q11EdgeS002G006082F00LogP3 q11EdgeS002G006082F00LogP2_exact hBridge19
theorem q11EdgeS002G006082F00LogP4_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F00LogP4 := by
  have hBridge1 : q11EdgeS002G006082F00LogP4 = N3.frac (359398356802047777152030020493367061088934985960001173893173157629656112590930001601) (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP3 = N3.frac (464175341243999580423311481040622582612186627894231001381020049) (2052690438125911215253353772730644404850316573348840654738844089518727569) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (2052690438125911215253353772730644404850316573348840654738844089518727569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464175341243999580423311481040622582612186627894231001381020049 : Int) * (774272833707307020849 : Int) * (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 : Int) = (359398356802047777152030020493367061088934985960001173893173157629656112590930001601 : Int) * 2052690438125911215253353772730644404850316573348840654738844089518727569 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP3 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (359398356802047777152030020493367061088934985960001173893173157629656112590930001601) (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359398356802047777152030020493367061088934985960001173893173157629656112590930001601 : Int) * 2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 = (359398356802047777152030020493367061088934985960001173893173157629656112590930001601 : Int) * 2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP3 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 3 q11EdgeS002G006082F00LogP3 q11EdgeS002G006082F00LogP4 q11EdgeS002G006082F00LogP3_exact hBridge19
theorem q11EdgeS002G006082F00LogP5_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F00LogP5 := by
  have hBridge1 : q11EdgeS002G006082F00LogP5 = N3.frac (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249) (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP4 = N3.frac (359398356802047777152030020493367061088934985960001173893173157629656112590930001601) (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359398356802047777152030020493367061088934985960001173893173157629656112590930001601 : Int) * (774272833707307020849 : Int) * (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 : Int) = (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249 : Int) * 2608742893703545763605637966423401182982070366183023147746810480187117637498617895595158024437441 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP4 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249) (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249 : Int) * 3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 = (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249 : Int) * 3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP4 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 4 q11EdgeS002G006082F00LogP4 q11EdgeS002G006082F00LogP5 q11EdgeS002G006082F00LogP4_exact hBridge19
theorem q11EdgeS002G006082F00LogP6_exact : (q11EdgeS002G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F00LogP6 := by
  have hBridge1 : q11EdgeS002G006082F00LogP6 = N3.frac (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401) (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761) := rfl
  have hBridge2 : q11EdgeS002G006082F00LogP5 = N3.frac (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249) (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449) := rfl
  have hBridge3 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hInt4 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge8 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge10 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge9.trans hBridge8
  have hInt11 : (3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278272384150871333664537303748412375645989629675906528351208892700392504213872681893354023683698110379249 : Int) * (774272833707307020849 : Int) * (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 : Int) = (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401 : Int) * 3315424166764350848011438725254089738351374701595213709580339477495848189805107618742069861287081202022311995852579550449 * 1270889582398652217930289 := rfl
  have hBridge15 : (q11EdgeS002G006082F00LogP5 * (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401) (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401 : Int) * 4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 = (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401 : Int) * 4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 := rfl
  have hBridge19 : (q11EdgeS002G006082F00LogP5 * (q11EdgeS002G006082F00LogY ^ 2)) = q11EdgeS002G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00LogY ^ 2) 5 q11EdgeS002G006082F00LogP5 q11EdgeS002G006082F00LogP6 q11EdgeS002G006082F00LogP5_exact hBridge19
def q11EdgeS002G006082F00LogPositive : QI := ⟨((1170329533461 : Rat) / 549755813888), ((585164766731 : Rat) / 274877906944)⟩
theorem q11EdgeS002G006082F00LogPositive_exact : logPos q11EdgeS002G006082F00LogArgument q11EdgeS002G006082F00LogK = q11EdgeS002G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082F00LogArgument q11EdgeS002G006082F00LogK q11EdgeS002G006082F00LogDown q11EdgeS002G006082F00LogUp q11EdgeS002G006082F00LogY q11EdgeS002G006082F00LogH0 q11EdgeS002G006082F00LogP6 q11EdgeS002G006082F00LogPositive
    q11EdgeS002G006082F00LogDown_exact q11EdgeS002G006082F00LogUp_exact q11EdgeS002G006082F00LogY_exact q11EdgeS002G006082F00LogH0_exact q11EdgeS002G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00LogDown = N3.frac (577581572345) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G006082F00LogUp = N3.frac (1155163144691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082F00LogY = N3.frac (27825758457) (1127337386233) := rfl
  have hBridge7 : q11EdgeS002G006082F00LogH0 = N3.frac (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804) (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695) := rfl
  have hBridge8 : q11EdgeS002G006082F00LogP6 = N3.frac (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401) (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (577581572345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577581572344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1127337386233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127337386232 rfl
  have hInt15 : (0 : Int) * 1127337386233 ≤ (27825758457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27825758457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G006082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27825758457 : Int) * (182385373824830732492518194355211007146499942945143794669253642510806585528632786183093802706473495361932023577824482014804 : Int) * (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) = (5075011358139390191247192835805882344126208225355852431599056060973131061164647565781695131083944352213630280929772978085076802197428 : Int) * 1127337386233 * 182348329172039296640629129888974935609325608587736754026918671262271650439280919030813842370789466111227159771891875274695 := rfl
  have hBridge21 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0) = N3.frac (5075011358139390191247192835805882344126208225355852431599056060973131061164647565781695131083944352213630280929772978085076802197428) (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5075011358139390191247192835805882344126208225355852431599056060973131061164647565781695131083944352213630280929772978085076802197428 : Int) * (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) = (10150022716278780382494385671611764688252416450711704863198112121946262122329295131563390262167888704427260561859545956170153604394856 : Int) * 1 * 205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) = N3.frac (10150022716278780382494385671611764688252416450711704863198112121946262122329295131563390262167888704427260561859545956170153604394856) (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4750078954914940066738179276638329566986064266744090020554325036728246220224715952159373207776190358652543318474756891344308548355229134366535110579136140313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27825758457 : Int) * (215458747418983457953230857369244091617997153689472626390099536287409642313230364199359989156500131064271326781854375739962401 : Int) * (4750078954914940066738179276638329566986064266744090020554325036728246220224715952159373207776190358652543318474756891344308548355229134366535110579136140313 : Int) = (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 1127337386233 * 4213538034773545339190891707557414226591778046424343222959034435658103151664995804389502598606657273741112470914787603452337769583057572840649761 := rfl
  have hBridge31 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) = N3.frac (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257) (4750078954914940066738179276638329566986064266744090020554325036728246220224715952159373207776190358652543318474756891344308548355229134366535110579136140313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1127337386233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27825758457 : Int) * (27825758457 : Int) * (1270889582398652217930289 : Int) = (774272833707307020849 : Int) * 1127337386233 * 1127337386233 := rfl
  have hBridge36 : (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) = N3.frac (774272833707307020849) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G006082F00LogY ^ 2) = (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogY) := pow_two q11EdgeS002G006082F00LogY
  have hBridge38 : (q11EdgeS002G006082F00LogY ^ 2) = N3.frac (774272833707307020849) (1270889582398652217930289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1270889582398652217930289 - (774272833707307020849 : Int) * 1) * (1270889582398652217930289 : Int) = (1270115309564944910909440 : Int) * 1 * 1270889582398652217930289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2)) = N3.frac (1270115309564944910909440) (1270889582398652217930289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4750078954914940066738179276638329566986064266744090020554325036728246220224715952159373207776190358652543318474756891344308548355229134366535110579136140313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1270889582398652217930289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4747185031521678853322509727074951190396947252068520308460264011114900727570406588116979781832375173607912794564591711062650068236980826079399273696833044480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1270115309564944910909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 1270889582398652217930289 * (4747185031521678853322509727074951190396947252068520308460264011114900727570406588116979781832375173607912794564591711062650068236980826079399273696833044480 : Int) = (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 4750078954914940066738179276638329566986064266744090020554325036728246220224715952159373207776190358652543318474756891344308548355229134366535110579136140313 * (1270115309564944910909440 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))) = N3.frac (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257) (4747185031521678853322509727074951190396947252068520308460264011114900727570406588116979781832375173607912794564591711062650068236980826079399273696833044480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4747185031521678853322509727074951190396947252068520308460264011114900727570406588116979781832375173607912794564591711062650068236980826079399273696833044480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * (2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 : Int) = (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 1 * 4747185031521678853322509727074951190396947252068520308460264011114900727570406588116979781832375173607912794564591711062650068236980826079399273696833044480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2)))) = N3.frac (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257) (2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G006082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G006082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G006082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1155163144691 : Int) * 549755813888 - (577581572345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155163144690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (577581572345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1155163144690 : Int) = (1 : Int) * 1099511627776 * (577581572345 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) / q11EdgeS002G006082F00LogDown) = N3.frac (1) (1155163144690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10150022716278780382494385671611764688252416450711704863198112121946262122329295131563390262167888704427260561859545956170153604394856 : Int) * 2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 - (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935) * (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) = (1289169924437764615417241928831085470834132473383820653840774968040925014716612516267504393282235217364851520783991054970821537905868568466315743599016256237 : Int) * 205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 * 2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) = N3.frac (1289169924437764615417241928831085470834132473383820653840774968040925014716612516267504393282235217364851520783991054970821537905868568466315743599016256237) (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G006082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1289169924437764615417241928831085470834132473383820653840774968040925014716612516267504393282235217364851520783991054970821537905868568466315743599016256237 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) * (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Int) = (5300749359861908604832506563384215286239811825894823097637823677795265963289147634650790677502027957636052395167024260713352696493763607173789048296443827177185959489981789 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogK : Rat) * L2.lo)) = N3.frac (5300749359861908604832506563384215286239811825894823097637823677795265963289147634650790677502027957636052395167024260713352696493763607173789048296443827177185959489981789) (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10150022716278780382494385671611764688252416450711704863198112121946262122329295131563390262167888704427260561859545956170153604394856 : Int) * 2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 + (5995303063128405877485217439915604554036767112676771685644313552921167237220714849609531252258911818483256281742794989888714412487775257 : Int) * 205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935) * (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) = (1289169924437764615549138596219910400138807257061963954029583844519813991800787414431770072501090944056261208333687114977453176104210058243867460673747311891 : Int) * 205568088792761485661210580801758061393466608805131170741774132183674693232233997532227784645081464754560357153364871173663500186273935 * 2373592515760839426661254863537475595198473626034260154230132005557450363785203294058489890916187586803956397282295855531325034118490413039699636848416522240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) = N3.frac (1289169924437764615549138596219910400138807257061963954029583844519813991800787414431770072501090944056261208333687114977453176104210058243867460673747311891) (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155163144690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1289169924437764615549138596219910400138807257061963954029583844519813991800787414431770072501090944056261208333687114977453176104210058243867460673747311891 : Int) * 1155163144690 + (1 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) * (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) = (1289169924460367065941871644602458173074812795186490015415467083312162457944727609568673177843049677907733998308128418038746789622191187710976234022156393747 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 * 1155163144690 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) / q11EdgeS002G006082F00LogDown)) = N3.frac (1289169924460367065941871644602458173074812795186490015415467083312162457944727609568673177843049677907733998308128418038746789622191187710976234022156393747) (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G006082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1289169924460367065941871644602458173074812795186490015415467083312162457944727609568673177843049677907733998308128418038746789622191187710976234022156393747 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640) * (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Int) = (5300749359864064142495294789396586387935874079112463598299315238247762303880359854793590498074473461752760449130148684067735765801723963168699690591236986770797685107962531 : Int) * 26109517673369233693273803498912231547183209886376861696531452061131954001637236234643388800078063454843520370105254410844575375303394543436696005332581744640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) / q11EdgeS002G006082F00LogDown)) + ((q11EdgeS002G006082F00LogK : Rat) * L2.hi)) = N3.frac (5300749359864064142495294789396586387935874079112463598299315238247762303880359854793590498074473461752760449130148684067735765801723963168699690591236986770797685107962531) (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340659066922 : Int) * 2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 ≤ (5300749359861908604832506563384215286239811825894823097637823677795265963289147634650790677502027957636052395167024260713352696493763607173789048296443827177185959489981789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2463083374145188383863581315032272884440169439750063155656971843247062898874330882571844026020531575046498517135169662747390577297210418031590682808753489882271587986571264 rfl
  have hInt114 : (5300749359861908604832506563384215286239811825894823097637823677795265963289147634650790677502027957636052395167024260713352696493763607173789048296443827177185959489981789 : Int) * 1099511627776 < ((2340659066922 : Int)+1) * 2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26914267739542307404748639011328299182496908361743875643711374863207982934640163365063627795506886146921928317067887114953723478641264959122055736910510117728412013428735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogK : Rat) * L2.lo))) = N3.frac (2340659066922) 1099511627776 := root129_rdn_cert (2340659066922 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340659066924 : Int)-1) * 2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 < (5300749359864064142495294789396586387935874079112463598299315238247762303880359854793590498074473461752760449130148684067735765801723963168699690591236986770797685107962531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343124456605214658224786900208514145575703571938446517566847191263842387338045720365224736619074605417260672882010751935563130961999016254576898265268575028556758626861055 rfl
  have hInt118 : (5300749359864064142495294789396586387935874079112463598299315238247762303880359854793590498074473461752760449130148684067735765801723963168699690591236986770797685107962531 : Int) * 1099511627776 ≤ (2340659066924 : Int) * 2489997641884730691268329954043601183622666348111807031300683218110270881808971045936907653816038461193420445452237549862344300775851682990712738545664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146873185279516033043543053835087038046962776173360513733836026846428494470925325571682917196963855776159772570226797926781169813852666736135840280395424971443241373138944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) / q11EdgeS002G006082F00LogDown)) + ((q11EdgeS002G006082F00LogK : Rat) * L2.hi))) = N3.frac (2340659066924) 1099511627776 := root129_rup_cert (2340659066924 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G006082F00LogPositive.lo = N3.frac (1170329533461) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G006082F00LogPositive.hi = N3.frac (585164766731) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340659066922 : Int) * 549755813888 = (1170329533461 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogK : Rat) * L2.lo))) = q11EdgeS002G006082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340659066924 : Int) * 274877906944 = (585164766731 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082F00LogY * q11EdgeS002G006082F00LogP6) / ((1 : Rat) - (q11EdgeS002G006082F00LogY ^ 2))))) + ((q11EdgeS002G006082F00LogUp - q11EdgeS002G006082F00LogDown) / q11EdgeS002G006082F00LogDown)) + ((q11EdgeS002G006082F00LogK : Rat) * L2.hi))) = q11EdgeS002G006082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G006082F00LogValue : QI := ⟨((1170329533461 : Rat) / 549755813888), ((585164766731 : Rat) / 274877906944)⟩
theorem q11EdgeS002G006082F00LogValue_exact : logI q11EdgeS002G006082F00LogArgument = q11EdgeS002G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082F00LogArgument q11EdgeS002G006082F00LogK q11EdgeS002G006082F00LogPositive q11EdgeS002G006082F00LogValue q11EdgeS002G006082F00LogK_exact q11EdgeS002G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00LogArgument = N3.frac (13248890572435628194087882768233145405037961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (13248890572435628194087882768233145405037961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13248890572435628194087882768233145405037960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F00LogPositive.lo = N3.frac (1170329533461) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G006082F00LogPositive.hi = N3.frac (585164766731) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G006082F00LogValue.lo = N3.frac (1170329533461) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G006082F00LogValue.hi = N3.frac (585164766731) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170329533461 : Int) * 549755813888 = (1170329533461 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G006082F00LogPositive.lo = q11EdgeS002G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585164766731 : Int) * 274877906944 = (585164766731 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G006082F00LogPositive.hi = q11EdgeS002G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082F00AtanMagnitude : Rat := ((1211643422637255253823 : Rat) / 63396915325000000000)
def q11EdgeS002G006082F00AtanReduced : Rat := ((63396915325000000000 : Rat) / 1211643422637255253823)
def q11EdgeS002G006082F00AtanRatio : Rat := ((63396915325000000000 : Rat) / 1211643422637255253823)
def q11EdgeS002G006082F00AtanDown : Rat := ((57529834489 : Rat) / 1099511627776)
def q11EdgeS002G006082F00AtanUp : Rat := ((28764917245 : Rat) / 549755813888)
def q11EdgeS002G006082F00AtanIndex : Nat := 0
theorem q11EdgeS002G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082F00AtanArgument = q11EdgeS002G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082F00AtanArgument = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (0 : Int) * 63396915325000000000 ≤ (1211643422637255253823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211643422637255253823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082F00AtanMagnitude = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211643422637255253823 : Int) * 63396915325000000000 = (1211643422637255253823 : Int) * 63396915325000000000 := rfl
  have hBridge11 : q11EdgeS002G006082F00AtanArgument = q11EdgeS002G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082F00AtanMagnitude = q11EdgeS002G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G006082F00AtanMagnitude = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (1 : Int) * 63396915325000000000 < (1211643422637255253823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148246507312255253822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63396915325000000000 * (1211643422637255253823 : Int) = (63396915325000000000 : Int) * 1 * (1211643422637255253823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082F00AtanMagnitude) = N3.frac (63396915325000000000) (1211643422637255253823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082F00AtanReduced = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hInt14 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63396915325000000000 : Int) * 1211643422637255253823 = (63396915325000000000 : Int) * 1211643422637255253823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082F00AtanMagnitude) = q11EdgeS002G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082F00AtanIndex_exact : atIdx q11EdgeS002G006082F00AtanReduced = q11EdgeS002G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G006082F00AtanReduced = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1211643422637255253823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211643422637255253822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63396915325000000000 : Int) * 8 < (1 : Int) * 1211643422637255253823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704468100037255253822 rfl
  have hBridge13 : q11EdgeS002G006082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082F00AtanIndex]
theorem q11EdgeS002G006082F00AtanRatio_exact : (q11EdgeS002G006082F00AtanReduced - (q11EdgeS002G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082F00AtanReduced * ((q11EdgeS002G006082F00AtanIndex : Rat) / 4)) = q11EdgeS002G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G006082F00AtanReduced = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63396915325000000000 : Int) * 1 - (0 : Int) * 1211643422637255253823) * (1211643422637255253823 : Int) = (63396915325000000000 : Int) * 1211643422637255253823 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082F00AtanReduced - ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (63396915325000000000) (1211643422637255253823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63396915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1211643422637255253823 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082F00AtanReduced * ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082F00AtanReduced * ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63396915325000000000 : Int) * 1 * (1211643422637255253823 : Int) = (63396915325000000000 : Int) * 1211643422637255253823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F00AtanReduced - ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F00AtanReduced * ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63396915325000000000) (1211643422637255253823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082F00AtanRatio = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hInt35 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1211643422637255253823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63396915325000000000 : Int) * 1211643422637255253823 = (63396915325000000000 : Int) * 1211643422637255253823 := rfl
  have hBridge38 : ((q11EdgeS002G006082F00AtanReduced - ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F00AtanReduced * ((q11EdgeS002G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082F00AtanDown_exact : rdn q11EdgeS002G006082F00AtanRatio = q11EdgeS002G006082F00AtanDown := by
  have hBridge1 : q11EdgeS002G006082F00AtanRatio = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hInt2 : 0 < (1211643422637255253823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57529834489 : Int) * 1211643422637255253823 ≤ (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961219429517125498553 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 < ((57529834489 : Int)+1) * 1211643422637255253823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250423993120129755269 rfl
  have hBridge5 : (rdn q11EdgeS002G006082F00AtanRatio) = N3.frac (57529834489) 1099511627776 := root129_rdn_cert (57529834489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57529834489 : Int) * 1099511627776 = (57529834489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082F00AtanRatio) = q11EdgeS002G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082F00AtanUp_exact : rup q11EdgeS002G006082F00AtanRatio = q11EdgeS002G006082F00AtanUp := by
  have hBridge1 : q11EdgeS002G006082F00AtanRatio = N3.frac (63396915325000000000) (1211643422637255253823) := rfl
  have hInt2 : 0 < (1211643422637255253823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57529834490 : Int)-1) * 1211643422637255253823 < (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961219429517125498552 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 ≤ (57529834490 : Int) * 1211643422637255253823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250423993120129755270 rfl
  have hBridge5 : (rup q11EdgeS002G006082F00AtanRatio) = N3.frac (57529834490) 1099511627776 := root129_rup_cert (57529834490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F00AtanUp = N3.frac (28764917245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57529834490 : Int) * 549755813888 = (28764917245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082F00AtanRatio) = q11EdgeS002G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082F00AtanH0 : Rat := ((8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082F00AtanH1 : Rat := ((2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082F00AtanH2 : Rat := ((1222035735660532615076432477452995847380645275631996772741259785354516204693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082F00AtanH3 : Rat := ((144381262888866895010542748643224302473465757589215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082F00AtanH4 : Rat := ((13268396879053935316747847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F00AtanP1 : Rat := ((3309681856331733891121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082F00AtanP2 : Rat := ((10953993990131472017036953775670279482636641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082F00AtanP3 : Rat := ((36254235163504987039021290879421813322983272111174319675499164561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082F00AtanP4 : Rat := ((119989984335836407468969223424463864412691789658183380680576010261383193123805235762881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082F00AtanP5 : Rat := ((397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082F00AtanP6 : Rat := ((1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082F00AtanH6_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 6 0 = q11EdgeS002G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082F00AtanH5_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 5 1 = q11EdgeS002G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3309681856331733891121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH6)) = q11EdgeS002G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 5 0 q11EdgeS002G006082F00AtanH6 q11EdgeS002G006082F00AtanH5 q11EdgeS002G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aee0268b8f786f0c : q11EdgeS002G006082F00AtanH4 = N3.frac (13268396879053935316747847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanH4_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 4 2 = q11EdgeS002G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH4 = N3.frac (13268396879053935316747847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aee0268b8f786f0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3309681856331733891121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3309681856331733891121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH5) = N3.frac (-3309681856331733891121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3309681856331733891121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268396879053935316747847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH5)) = N3.frac (13268396879053935316747847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268396879053935316747847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268396879053935316747847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH5)) = q11EdgeS002G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 4 1 q11EdgeS002G006082F00AtanH5 q11EdgeS002G006082F00AtanH4 q11EdgeS002G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dca41498668bf89b : q11EdgeS002G006082F00AtanH3 = N3.frac (144381262888866895010542748643224302473465757589215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanH3_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 3 3 = q11EdgeS002G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH3 = N3.frac (144381262888866895010542748643224302473465757589215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dca41498668bf89b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH4 = N3.frac (13268396879053935316747847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aee0268b8f786f0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3309681856331733891121 : Int) * (13268396879053935316747847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43914172413213413088864256526816638924509166487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH4) = N3.frac (-43914172413213413088864256526816638924509166487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43914172413213413088864256526816638924509166487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144381262888866895010542748643224302473465757589215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH4)) = N3.frac (144381262888866895010542748643224302473465757589215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144381262888866895010542748643224302473465757589215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144381262888866895010542748643224302473465757589215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH4)) = q11EdgeS002G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 3 2 q11EdgeS002G006082F00AtanH4 q11EdgeS002G006082F00AtanH3 q11EdgeS002G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64f406c316d02b18 : q11EdgeS002G006082F00AtanH2 = N3.frac (1222035735660532615076432477452995847380645275631996772741259785354516204693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanH2_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 2 4 = q11EdgeS002G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH2 = N3.frac (1222035735660532615076432477452995847380645275631996772741259785354516204693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_64f406c316d02b18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH3 = N3.frac (144381262888866895010542748643224302473465757589215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dca41498668bf89b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3309681856331733891121 : Int) * (144381262888866895010542748643224302473465757589215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-477856046177545064958538112369336817560212980561433047402662428253860015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH3) = N3.frac (-477856046177545064958538112369336817560212980561433047402662428253860015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-477856046177545064958538112369336817560212980561433047402662428253860015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222035735660532615076432477452995847380645275631996772741259785354516204693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH3)) = N3.frac (1222035735660532615076432477452995847380645275631996772741259785354516204693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222035735660532615076432477452995847380645275631996772741259785354516204693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222035735660532615076432477452995847380645275631996772741259785354516204693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH3)) = q11EdgeS002G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 2 3 q11EdgeS002G006082F00AtanH3 q11EdgeS002G006082F00AtanH2 q11EdgeS002G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81dfa8ded8d450e1 : q11EdgeS002G006082F00AtanH1 = N3.frac (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanH1_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 1 5 = q11EdgeS002G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH1 = N3.frac (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81dfa8ded8d450e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH2 = N3.frac (1222035735660532615076432477452995847380645275631996772741259785354516204693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_64f406c316d02b18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3309681856331733891121 : Int) * (1222035735660532615076432477452995847380645275631996772741259785354516204693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4044549502104667641094282887381944103487567206161574764701530746042669264669575059241257811230853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH2) = N3.frac (-4044549502104667641094282887381944103487567206161574764701530746042669264669575059241257811230853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4044549502104667641094282887381944103487567206161574764701530746042669264669575059241257811230853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH2)) = N3.frac (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH2)) = q11EdgeS002G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 1 4 q11EdgeS002G006082F00AtanH2 q11EdgeS002G006082F00AtanH1 q11EdgeS002G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a5b3d7e2029040b : q11EdgeS002G006082F00AtanH0 = N3.frac (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanH0_exact : hsum (-q11EdgeS002G006082F00AtanDown ^ 2) 0 6 = q11EdgeS002G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge8 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (-3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F00AtanH0 = N3.frac (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a5b3d7e2029040b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F00AtanH1 = N3.frac (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81dfa8ded8d450e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3309681856331733891121 : Int) * (2463020476986546477525155787738450748262636156115772374524131526288621114011970260217279952600514427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8151814184455905799507168389608473818702660615975333585913902337876244202232838322909598746588071800906891605735007702667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH1) = N3.frac (-8151814184455905799507168389608473818702660615975333585913902337876244202232838322909598746588071800906891605735007702667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8151814184455905799507168389608473818702660615975333585913902337876244202232838322909598746588071800906891605735007702667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH1)) = N3.frac (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F00AtanDown ^ 2)) * q11EdgeS002G006082F00AtanH1)) = q11EdgeS002G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F00AtanDown ^ 2) 0 5 q11EdgeS002G006082F00AtanH1 q11EdgeS002G006082F00AtanH0 q11EdgeS002G006082F00AtanH1_exact hBridge33
theorem q11EdgeS002G006082F00AtanP0_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d313c3847d4725d7 : q11EdgeS002G006082F00AtanP1 = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP1_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP1 = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d313c3847d4725d7
  have hBridge2 : q11EdgeS002G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP0 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3309681856331733891121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3309681856331733891121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP0 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 0 q11EdgeS002G006082F00AtanP0 q11EdgeS002G006082F00AtanP1 q11EdgeS002G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6da0328877442bc : q11EdgeS002G006082F00AtanP2 = N3.frac (10953993990131472017036953775670279482636641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP2_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP2 = N3.frac (10953993990131472017036953775670279482636641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6da0328877442bc
  have hBridge2 : q11EdgeS002G006082F00AtanP1 = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d313c3847d4725d7
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3309681856331733891121 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10953993990131472017036953775670279482636641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP1 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (10953993990131472017036953775670279482636641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10953993990131472017036953775670279482636641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10953993990131472017036953775670279482636641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP1 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 1 q11EdgeS002G006082F00AtanP1 q11EdgeS002G006082F00AtanP2 q11EdgeS002G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_944a54e19e594fa5 : q11EdgeS002G006082F00AtanP3 = N3.frac (36254235163504987039021290879421813322983272111174319675499164561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP3_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP3 = N3.frac (36254235163504987039021290879421813322983272111174319675499164561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_944a54e19e594fa5
  have hBridge2 : q11EdgeS002G006082F00AtanP2 = N3.frac (10953993990131472017036953775670279482636641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6da0328877442bc
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10953993990131472017036953775670279482636641 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36254235163504987039021290879421813322983272111174319675499164561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP2 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (36254235163504987039021290879421813322983272111174319675499164561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36254235163504987039021290879421813322983272111174319675499164561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36254235163504987039021290879421813322983272111174319675499164561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP2 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 2 q11EdgeS002G006082F00AtanP2 q11EdgeS002G006082F00AtanP3 q11EdgeS002G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bec8b2f2ac99e44 : q11EdgeS002G006082F00AtanP4 = N3.frac (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP4_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP4 = N3.frac (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9bec8b2f2ac99e44
  have hBridge2 : q11EdgeS002G006082F00AtanP3 = N3.frac (36254235163504987039021290879421813322983272111174319675499164561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_944a54e19e594fa5
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36254235163504987039021290879421813322983272111174319675499164561 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP3 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP3 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 3 q11EdgeS002G006082F00AtanP3 q11EdgeS002G006082F00AtanP4 q11EdgeS002G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c54fbaf85097ada5 : q11EdgeS002G006082F00AtanP5 = N3.frac (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP5_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP5 = N3.frac (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c54fbaf85097ada5
  have hBridge2 : q11EdgeS002G006082F00AtanP4 = N3.frac (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9bec8b2f2ac99e44
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119989984335836407468969223424463864412691789658183380680576010261383193123805235762881 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP4 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP4 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 4 q11EdgeS002G006082F00AtanP4 q11EdgeS002G006082F00AtanP5 q11EdgeS002G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9fba99ff6285775 : q11EdgeS002G006082F00AtanP6 = N3.frac (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanP6_exact : (q11EdgeS002G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G006082F00AtanP6 = N3.frac (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9fba99ff6285775
  have hBridge2 : q11EdgeS002G006082F00AtanP5 = N3.frac (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c54fbaf85097ada5
  have hBridge3 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57529834489 : Int) * (57529834489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3309681856331733891121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F00AtanDown ^ 2) = (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanDown) := pow_two q11EdgeS002G006082F00AtanDown
  have hBridge10 : (q11EdgeS002G006082F00AtanDown ^ 2) = N3.frac (3309681856331733891121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (397128674097846712783545172084137066123921130716736781720241792204311668812816421420801285940909301027279601 : Int) * (3309681856331733891121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F00AtanP5 * (q11EdgeS002G006082F00AtanDown ^ 2)) = N3.frac (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F00AtanP5 * (q11EdgeS002G006082F00AtanDown ^ 2)) = q11EdgeS002G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F00AtanDown ^ 2) 5 q11EdgeS002G006082F00AtanP5 q11EdgeS002G006082F00AtanP6 q11EdgeS002G006082F00AtanP5_exact hBridge19
def q11EdgeS002G006082F00AtanSeries : QI := ⟨((8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Rat) / (45045 * 2 ^ 520)), ((8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F00AtanShifted : QI := ⟨((8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Rat) / (45045 * 2 ^ 520)), ((8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F00AtanPositive : QI := ⟨((4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082F00AtanValue : QI := ⟨((834815702759 : Rat) / 549755813888), ((104351962845 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_36f6421fe686fa9a : q11EdgeS002G006082F00AtanSeries.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a54df3cc63d271b : q11EdgeS002G006082F00AtanSeries.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanSeries_exact : atser q11EdgeS002G006082F00AtanRatio = q11EdgeS002G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082F00AtanRatio q11EdgeS002G006082F00AtanDown q11EdgeS002G006082F00AtanUp q11EdgeS002G006082F00AtanH0 q11EdgeS002G006082F00AtanP6 q11EdgeS002G006082F00AtanSeries
    q11EdgeS002G006082F00AtanDown_exact q11EdgeS002G006082F00AtanUp_exact q11EdgeS002G006082F00AtanH0_exact q11EdgeS002G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00AtanDown = N3.frac (57529834489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F00AtanUp = N3.frac (28764917245) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082F00AtanH0 = N3.frac (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a5b3d7e2029040b
  have hBridge7 : q11EdgeS002G006082F00AtanP6 = N3.frac (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9fba99ff6285775
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57529834489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57529834489 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57529834489 : Int) * (8939344013386682357358252762600827670733727911537284138372320768075467766086121901068811550369089514124497599279835056845173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (514278981530368836375636632710652625071722755940699590033124587646199015644189160288366760692665206609207774626846756415522709188571597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) = N3.frac (514278981530368836375636632710652625071722755940699590033124587646199015644189160288366760692665206609207774626846756415522709188571597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57529834489 : Int) * (1314369567290721474303144885722350486123958348052981231858093895831131209015758603963976411133064347666527850575339240608958322721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) = N3.frac (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat)) = N3.frac (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((514278981530368836375636632710652625071722755940699590033124587646199015644189160288366760692665206609207774626846756415522709188571597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) - ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat))) = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((514278981530368836375636632710652625071722755940699590033124587646199015644189160288366760692665206609207774626846756415522709188571597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (75615463663613754562057991887793642674760014901017865671819475762186185548319057078825262250785408876642100608908189937260319876838178124569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8082426810343312765372660458836472178677650578238039836367624284010651238033845049876464603652841625698483285580090887922191016089304557679654394887242184711521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) + ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat))) = N3.frac (8082426810343312765372660458836472178677650578238039836367624284010651238033845049876464603652841625698483285580090887922191016089304557679654394887242184711521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28764917245 : Int) * 1099511627776 - (57529834489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082F00AtanUp - q11EdgeS002G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8082426810343312765372660458836472178677650578238039836367624284010651238033845049876464603652841625698483285580090887922191016089304557679654394887242184711521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) + ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F00AtanUp - q11EdgeS002G006082F00AtanDown)) = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082F00AtanSeries.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f6421fe686fa9a
  have hBridge52 : q11EdgeS002G006082F00AtanSeries.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a54df3cc63d271b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) - ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat))) = q11EdgeS002G006082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanH0) + ((q11EdgeS002G006082F00AtanDown * q11EdgeS002G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F00AtanUp - q11EdgeS002G006082F00AtanDown)) = q11EdgeS002G006082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_979fa8e89af40eb8 : q11EdgeS002G006082F00AtanShifted.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_178bb5e76ce33f57 : q11EdgeS002G006082F00AtanShifted.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanShifted_exact : atanS q11EdgeS002G006082F00AtanReduced = q11EdgeS002G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082F00AtanReduced q11EdgeS002G006082F00AtanRatio q11EdgeS002G006082F00AtanIndex q11EdgeS002G006082F00AtanSeries q11EdgeS002G006082F00AtanShifted
    q11EdgeS002G006082F00AtanIndex_exact q11EdgeS002G006082F00AtanRatio_exact q11EdgeS002G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00AtanSeries.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f6421fe686fa9a
  have hBridge5 : q11EdgeS002G006082F00AtanSeries.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a54df3cc63d271b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082F00AtanSeries.lo) = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082F00AtanSeries.hi) = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082F00AtanShifted.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_979fa8e89af40eb8
  have hBridge17 : q11EdgeS002G006082F00AtanShifted.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_178bb5e76ce33f57
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082F00AtanSeries.lo) = q11EdgeS002G006082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082F00AtanSeries.hi) = q11EdgeS002G006082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f437de741e41e434 : q11EdgeS002G006082F00AtanPositive.lo = N3.frac (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3caec7f9041f1090 : q11EdgeS002G006082F00AtanPositive.hi = N3.frac (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F00AtanPositive_exact : atanP q11EdgeS002G006082F00AtanMagnitude = q11EdgeS002G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082F00AtanMagnitude q11EdgeS002G006082F00AtanReduced q11EdgeS002G006082F00AtanShifted q11EdgeS002G006082F00AtanPositive
    q11EdgeS002G006082F00AtanReduced_exact q11EdgeS002G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00AtanMagnitude = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (1 : Int) * 63396915325000000000 < (1211643422637255253823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148246507312255253822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082F00AtanShifted.lo = N3.frac (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_979fa8e89af40eb8
  have hBridge24 : q11EdgeS002G006082F00AtanShifted.hi = N3.frac (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_178bb5e76ce33f57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8082426810483931928821644328899056225893683754480485439703967909501101963280169919851600946011160814110978281420985292034554777417630011744127935698864025689441 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F00AtanShifted.hi) = N3.frac (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8082426810343312241357497269993153063615766795828096100280721019956842132324878017926198753801776069439415887637207372792433796355548292465637648398667781448351 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F00AtanShifted.lo) = N3.frac (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082F00AtanPositive.lo = N3.frac (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f437de741e41e434
  have hBridge46 : q11EdgeS002G006082F00AtanPositive.hi = N3.frac (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3caec7f9041f1090
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F00AtanShifted.hi) = q11EdgeS002G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F00AtanShifted.lo) = q11EdgeS002G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082F00AtanValue_exact : atanI q11EdgeS002G006082F00AtanArgument = q11EdgeS002G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082F00AtanArgument q11EdgeS002G006082F00AtanMagnitude q11EdgeS002G006082F00AtanPositive q11EdgeS002G006082F00AtanValue
    q11EdgeS002G006082F00AtanMagnitude_exact q11EdgeS002G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00AtanArgument = N3.frac (1211643422637255253823) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (0 : Int) * 63396915325000000000 ≤ (1211643422637255253823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211643422637255253823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F00AtanPositive.lo = N3.frac (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f437de741e41e434
  have hBridge10 : q11EdgeS002G006082F00AtanPositive.hi = N3.frac (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3caec7f9041f1090
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1669631405518 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 958333412618814129259985264106317606613108974784201776393788677331212579184514211131286809788963843363868367804490808115208786260644411051557925158648428480112748749737951232 rfl
  have hInt13 : (4478114538424263159935220931824242101628087724085509353331249704365340425250694413776504801867340278255728876372418647216958052079799850559079447028419826717616032255755374307 : Int) * 1099511627776 < ((1669631405518 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1990664186034820081434897333765666469618863844495995292451708516186594357996457095363051216387443211813365445926028059856995040161543739550185745346620409919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082F00AtanPositive.lo) = N3.frac (1669631405518) 1099511627776 := root129_rdn_cert (1669631405518 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1669631405520 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 958344418225574997367291437104971153396096461628255852076314192930811650534171392307678833668815977114989955843951930465028874987694197929205053039594432185878453218101428223 rfl
  have hInt17 : (4478114538426945267636278539196666445668125189417329702702263368082260282492720283493586523629992738103011555764618468122920076042367272613450244894741663852786653989629374749 : Int) * 1099511627776 ≤ (1669631405520 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1990653180428059213327591160767012922835876357651941216769183000586995286646799914186659192507591078062243857886566937507174951434493952672538617465674406214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082F00AtanPositive.hi) = N3.frac (1669631405520) 1099511627776 := root129_rup_cert (1669631405520 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082F00AtanValue.lo = N3.frac (834815702759) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G006082F00AtanValue.hi = N3.frac (104351962845) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669631405518 : Int) * 549755813888 = (834815702759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082F00AtanPositive.lo) = q11EdgeS002G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669631405520 : Int) * 68719476736 = (104351962845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082F00AtanPositive.hi) = q11EdgeS002G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082F00 : EV := ⟨⟨((14310988019 : Rat) / 34359738368), ((114487904153 : Rat) / 274877906944)⟩, ⟨((1170329533461 : Rat) / 1099511627776), ((585164766731 : Rat) / 549755813888)⟩, ⟨((834815702759 : Rat) / 549755813888), ((104351962845 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G006082F00AtU_exact : edge q11EdgeS002G006082F00U q11EdgeS002G006082Y = q11EdgeS002G006082F00 := by
  refine q11Edge082_exact q11EdgeS002G006082F00U q11EdgeS002G006082Y q11EdgeS002G006082F00LogArgument q11EdgeS002G006082F00AtanArgument q11EdgeS002G006082F00LogValue q11EdgeS002G006082F00AtanValue q11EdgeS002G006082F00
    q11EdgeS002G006082F00LogArgument_exact q11EdgeS002G006082F00AtanArgument_exact q11EdgeS002G006082F00LogValue_exact q11EdgeS002G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F00U = N3.frac (3634930267911765761469) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (3634930267911765761469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634930267911765761469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082F00LogValue.lo = N3.frac (1170329533461) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G006082F00LogValue.hi = N3.frac (585164766731) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1170329533461 : Int) * (1099511627776 : Int) = (1170329533461 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) = N3.frac (1170329533461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585164766731 : Int) * (549755813888 : Int) = (585164766731 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) = N3.frac (585164766731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082F00AtanValue.lo = N3.frac (834815702759) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G006082F00AtanValue.hi = N3.frac (104351962845) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1170329533461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70817905685 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (70817905685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634930267911765761469 : Int) * (70817905685 : Int) * (276091372932398715114467885056000 : Int) = (51483629776905441919504769810253 : Int) * 1255518204436151405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (51483629776905441919504769810253) (276091372932398715114467885056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (834815702759 : Int) * (2156963851034364961831780352 : Int) = (496169441435556486390703125 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.lo) = N3.frac (496169441435556486390703125) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((51483629776905441919504769810253 : Int) * 2156963851034364961831780352 + (496169441435556486390703125 : Int) * 276091372932398715114467885056000) * (276091372932398715114467885056000 : Int) = (114993318280656672177514769810253 : Int) * 276091372932398715114467885056000 * 2156963851034364961831780352 := rfl
  have hBridge57 : ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.lo)) = N3.frac (114993318280656672177514769810253) (276091372932398715114467885056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585164766731 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35408952843 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (35408952843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (40601672490058634575657041920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634930267911765761469 : Int) * (35408952843 : Int) * (40601672490058634575657041920000 : Int) = (7571122026122415878395165141551 : Int) * 1255518204436151405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (7571122026122415878395165141551) (40601672490058634575657041920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269620481379295620228972544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (104351962845 : Int) * (269620481379295620228972544 : Int) = (62021180179518854058984375 : Int) * 251103640887230281 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.hi) = N3.frac (62021180179518854058984375) (269620481379295620228972544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (40601672490058634575657041920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269620481379295620228972544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7571122026122415878395165141551 : Int) * 269620481379295620228972544 + (62021180179518854058984375 : Int) * 40601672490058634575657041920000) * (690228432330996787786169712640000 : Int) = (287483295703649336323717807406367 : Int) * 40601672490058634575657041920000 * 269620481379295620228972544 := rfl
  have hBridge77 : ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.hi)) = N3.frac (287483295703649336323717807406367) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (276091372932398715114467885056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (457951616608 : Int) * 276091372932398715114467885056000 ≤ (114993318280656672177514769810253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214270154201863249259294074339328 rfl
  have hInt80 : (114993318280656672177514769810253 : Int) * 1099511627776 < ((457951616608 : Int)+1) * 276091372932398715114467885056000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61821218730535465855173810716671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.lo))) = N3.frac (457951616608) 1099511627776 := root129_rdn_cert (457951616608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((457951616612 : Int)-1) * 690228432330996787786169712640000 < (287483295703649336323717807406367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672431073068530406358928213409791 rfl
  have hInt84 : (287483295703649336323717807406367 : Int) * 1099511627776 ≤ (457951616612 : Int) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17797359262466381427241499230208 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.hi))) = N3.frac (457951616612) 1099511627776 := root129_rup_cert (457951616612 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082F00.g.lo = N3.frac (14310988019) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (457951616608 : Int) * 34359738368 = (14310988019 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.lo))) = q11EdgeS002G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082F00.g.hi = N3.frac (114487904153) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (457951616612 : Int) * 274877906944 = (114487904153 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F00AtanValue.hi))) = q11EdgeS002G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082F00.l.lo = N3.frac (1170329533461) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1170329533461 : Int) * 1099511627776 = (1170329533461 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.lo) = q11EdgeS002G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082F00.l.hi = N3.frac (585164766731) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585164766731 : Int) * 549755813888 = (585164766731 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F00LogValue.hi) = q11EdgeS002G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082F00.a.lo = N3.frac (834815702759) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (834815702759 : Int) * 549755813888 = (834815702759 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G006082F00AtanValue.lo = q11EdgeS002G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082F00.a.hi = N3.frac (104351962845) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104351962845 : Int) * 68719476736 = (104351962845 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G006082F00AtanValue.hi = q11EdgeS002G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082F00_exact : edge (q11EdgeS002G006082X + frequencyEdge 0) q11EdgeS002G006082Y = q11EdgeS002G006082F00 := by
  rw [q11EdgeS002G006082F00U_exact]
  exact q11EdgeS002G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
