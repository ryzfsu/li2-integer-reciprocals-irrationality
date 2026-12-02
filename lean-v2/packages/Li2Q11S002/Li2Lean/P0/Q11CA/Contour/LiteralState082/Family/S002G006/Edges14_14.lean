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
def q11EdgeS002G006082E0U : Rat := ((3007171165693690058969 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082E0LogArgument : Rat := ((9079250939634073689739283755682414697342961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082E0AtanArgument : Rat := ((3007171165693690058969 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082E0U_exact : q11EdgeS002G006082X = q11EdgeS002G006082E0U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082E0U = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007171165693690058969 : Int) * 1255518204436151405000 = (3007171165693690058969 : Int) * 1255518204436151405000 := rfl
  have hBridge6 : q11EdgeS002G006082X = q11EdgeS002G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G006082E0LogArgument_exact : q11EdgeS002G006082E0U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082E0LogArgument := by
  have hBridge1 : q11EdgeS002G006082E0U = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007171165693690058969 : Int) * (3007171165693690058969 : Int) * (1576325961670577673545581288083474025000000 : Int) = (9043078419779546711038658755682414697342961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082E0U * q11EdgeS002G006082E0U) = N3.frac (9043078419779546711038658755682414697342961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0U ^ 2) = (q11EdgeS002G006082E0U * q11EdgeS002G006082E0U) := pow_two q11EdgeS002G006082E0U
  have hBridge8 : (q11EdgeS002G006082E0U ^ 2) = N3.frac (9043078419779546711038658755682414697342961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9043078419779546711038658755682414697342961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082E0U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082E0LogArgument = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 = (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082E0U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082E0AtanArgument_exact : q11EdgeS002G006082E0U / q11EdgeS002G006082Y = q11EdgeS002G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G006082E0U = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007171165693690058969 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (3007171165693690058969 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082E0U / q11EdgeS002G006082Y) = N3.frac (3007171165693690058969) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082E0AtanArgument = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007171165693690058969 : Int) * 190190745975000000000 = (3007171165693690058969 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082E0U / q11EdgeS002G006082Y) = q11EdgeS002G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082E0LogK : Int := 3
def q11EdgeS002G006082E0LogDown : Rat := ((791614664603 : Rat) / 1099511627776)
def q11EdgeS002G006082E0LogUp : Rat := ((197903666151 : Rat) / 274877906944)
def q11EdgeS002G006082E0LogY : Rat := ((-307896963173 : Rat) / 1891126292379)
theorem q11EdgeS002G006082E0LogK_exact : logRed q11EdgeS002G006082E0LogArgument = q11EdgeS002G006082E0LogK := by
  have hBridge1 : q11EdgeS002G006082E0LogArgument = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (174130017874183252128904559335699530842641 : Int) * 9079250939634073689739283755682414697342961 + (-1002946196944683201369115322599639241721444 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082E0LogArgument.num = (9079250939634073689739283755682414697342961 : Int) ∧ q11EdgeS002G006082E0LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (174130017874183252128904559335699530842641) (-1002946196944683201369115322599639241721444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9079250939634073689739283755682414697342961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9079250939634073689739283755682414697342961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9079250939634073689739283755682414697342961 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9079250939634073689739283755682414697342961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (9079250939634073689739283755682414697342961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6305303846682310694182325152333896100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305303846682310694182325152333896099999999 rfl
  have hInt41 : (4 : Int) * 6305303846682310694182325152333896100000000 < (9079250939634073689739283755682414697342961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016537432172978292488550657711659692028882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9079250939634073689739283755682414697342961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G006082E0LogDown_exact : rdn (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK) = q11EdgeS002G006082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogArgument = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12610607693364621388364650304667792200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9079250939634073689739283755682414697342961 : Int) * 1 * (12610607693364621388364650304667792200000000 : Int) = (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK) = N3.frac (9079250939634073689739283755682414697342961) (12610607693364621388364650304667792200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12610607693364621388364650304667792200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791614664603 : Int) * 12610607693364621388364650304667792200000000 ≤ (9079250939634073689739283755682414697342961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 991647462811413671750385834325934645684736 rfl
  have hInt18 : (9079250939634073689739283755682414697342961 : Int) * 1099511627776 < ((791614664603 : Int)+1) * 12610607693364621388364650304667792200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11618960230553207716614264470341857554315263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK)) = N3.frac (791614664603) 1099511627776 := root129_rdn_cert (791614664603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082E0LogDown = N3.frac (791614664603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791614664603 : Int) * 1099511627776 = (791614664603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK)) = q11EdgeS002G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082E0LogUp_exact : rup (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK) = q11EdgeS002G006082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogArgument = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12610607693364621388364650304667792200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9079250939634073689739283755682414697342961 : Int) * 1 * (12610607693364621388364650304667792200000000 : Int) = (9079250939634073689739283755682414697342961 : Int) * 1576325961670577673545581288083474025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK) = N3.frac (9079250939634073689739283755682414697342961) (12610607693364621388364650304667792200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12610607693364621388364650304667792200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791614664604 : Int)-1) * 12610607693364621388364650304667792200000000 < (9079250939634073689739283755682414697342961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991647462811413671750385834325934645684735 rfl
  have hInt18 : (9079250939634073689739283755682414697342961 : Int) * 1099511627776 ≤ (791614664604 : Int) * 12610607693364621388364650304667792200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11618960230553207716614264470341857554315264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK)) = N3.frac (791614664604) 1099511627776 := root129_rup_cert (791614664604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082E0LogUp = N3.frac (197903666151) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791614664604 : Int) * 274877906944 = (197903666151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082E0LogArgument / pow2z q11EdgeS002G006082E0LogK)) = q11EdgeS002G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082E0LogY_exact : logCoordinate q11EdgeS002G006082E0LogDown = q11EdgeS002G006082E0LogY := by
  have hBridge1 : q11EdgeS002G006082E0LogDown = N3.frac (791614664603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791614664603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307896963173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082E0LogDown - (1 : Rat)) = N3.frac (-307896963173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791614664603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891126292379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082E0LogDown + (1 : Rat)) = N3.frac (1891126292379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307896963173 : Int) * 1099511627776 * (1891126292379 : Int) = (-307896963173 : Int) * 1099511627776 * (1891126292379 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082E0LogDown - (1 : Rat)) / (q11EdgeS002G006082E0LogDown + (1 : Rat))) = N3.frac (-307896963173) (1891126292379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082E0LogDown = ((q11EdgeS002G006082E0LogDown - (1 : Rat)) / (q11EdgeS002G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082E0LogDown = N3.frac (-307896963173) (1891126292379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt23 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307896963173 : Int) * 1891126292379 = (-307896963173 : Int) * 1891126292379 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082E0LogDown = q11EdgeS002G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082E0LogH0 : Rat := ((75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404 : Rat) / 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795)
def q11EdgeS002G006082E0LogH1 : Rat := ((7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921 : Rat) / 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995)
def q11EdgeS002G006082E0LogH2 : Rat := ((1196764409157287679253327784771181706977047710307137739145242062338130687264 : Rat) / 5870332096678839623782869376849257074274283306865628717388778246662642704195)
def q11EdgeS002G006082E0LogH3 : Rat := ((47885781743443794208053242659523268148657086749165 : Rat) / 328285424648951582195131730323231100335254424881279)
def q11EdgeS002G006082E0LogH4 : Rat := ((1488635187051073125641756 : Rat) / 13113315063666190976092017)
def q11EdgeS002G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082E0LogP1 : Rat := ((94800539931155718227929 : Rat) / 3576358653727142993479641)
def q11EdgeS002G006082E0LogP2 : Rat := ((8987142371238649828930559696032307347995629041 : Rat) / 12790341220089022682927210272333679233841081488881)
def q11EdgeS002G006082E0LogP3 : Rat := ((851985949231591110922252757098005600762784643507346701055302169686089 : Rat) / 45742847506588360704801579559864340838500908884667236758873596727241371721)
def q11EdgeS002G006082E0LogP4 : Rat := ((80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681 : Rat) / 163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161)
def q11EdgeS002G006082E0LogP5 : Rat := ((7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649 : Rat) / 585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201)
def q11EdgeS002G006082E0LogP6 : Rat := ((725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921 : Rat) / 2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841)
theorem q11EdgeS002G006082E0LogH6_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 6 0 = q11EdgeS002G006082E0LogH6 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082E0LogH5_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 5 1 = q11EdgeS002G006082E0LogH5 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3576358653727142993479641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH6)) = q11EdgeS002G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 5 0 q11EdgeS002G006082E0LogH6 q11EdgeS002G006082E0LogH5 q11EdgeS002G006082E0LogH6_exact hBridge32
theorem q11EdgeS002G006082E0LogH4_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 4 2 = q11EdgeS002G006082E0LogH4 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH4 = N3.frac (1488635187051073125641756) (13113315063666190976092017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39339945190998572928276051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (1 : Int) * (39339945190998572928276051 : Int) = (94800539931155718227929 : Int) * 3576358653727142993479641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH5) = N3.frac (94800539931155718227929) (39339945190998572928276051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39339945190998572928276051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13113315063666190976092017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39339945190998572928276051 + (94800539931155718227929 : Int) * 9) * (13113315063666190976092017 : Int) = (1488635187051073125641756 : Int) * 9 * 39339945190998572928276051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH5)) = N3.frac (1488635187051073125641756) (13113315063666190976092017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13113315063666190976092017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13113315063666190976092017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1488635187051073125641756 : Int) * 13113315063666190976092017 = (1488635187051073125641756 : Int) * 13113315063666190976092017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH5)) = q11EdgeS002G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 4 1 q11EdgeS002G006082E0LogH5 q11EdgeS002G006082E0LogH4 q11EdgeS002G006082E0LogH5_exact hBridge32
theorem q11EdgeS002G006082E0LogH3_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 3 3 = q11EdgeS002G006082E0LogH3 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH3 = N3.frac (47885781743443794208053242659523268148657086749165) (328285424648951582195131730323231100335254424881279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH4 = N3.frac (1488635187051073125641756) (13113315063666190976092017) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13113315063666190976092017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46897917806993083170733104331890157190750632125897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (1488635187051073125641756 : Int) * (46897917806993083170733104331890157190750632125897 : Int) = (141123419492958719617162618233301565415207803324 : Int) * 3576358653727142993479641 * 13113315063666190976092017 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH4) = N3.frac (141123419492958719617162618233301565415207803324) (46897917806993083170733104331890157190750632125897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46897917806993083170733104331890157190750632125897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328285424648951582195131730323231100335254424881279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46897917806993083170733104331890157190750632125897 + (141123419492958719617162618233301565415207803324 : Int) * 7) * (328285424648951582195131730323231100335254424881279 : Int) = (47885781743443794208053242659523268148657086749165 : Int) * 7 * 46897917806993083170733104331890157190750632125897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH4)) = N3.frac (47885781743443794208053242659523268148657086749165) (328285424648951582195131730323231100335254424881279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328285424648951582195131730323231100335254424881279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328285424648951582195131730323231100335254424881279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47885781743443794208053242659523268148657086749165 : Int) * 328285424648951582195131730323231100335254424881279 = (47885781743443794208053242659523268148657086749165 : Int) * 328285424648951582195131730323231100335254424881279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH4)) = q11EdgeS002G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 3 2 q11EdgeS002G006082E0LogH4 q11EdgeS002G006082E0LogH3 q11EdgeS002G006082E0LogH4_exact hBridge32
theorem q11EdgeS002G006082E0LogH2_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 2 4 = q11EdgeS002G006082E0LogH2 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH2 = N3.frac (1196764409157287679253327784771181706977047710307137739145242062338130687264) (5870332096678839623782869376849257074274283306865628717388778246662642704195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH3 = N3.frac (47885781743443794208053242659523268148657086749165) (328285424648951582195131730323231100335254424881279) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328285424648951582195131730323231100335254424881279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1174066419335767924756573875369851414854856661373125743477755649332528540839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (47885781743443794208053242659523268148657086749165 : Int) * (1174066419335767924756573875369851414854856661373125743477755649332528540839 : Int) = (4539597964303950899350781880266058424438209786802399133497282601120429285 : Int) * 3576358653727142993479641 * 328285424648951582195131730323231100335254424881279 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH3) = N3.frac (4539597964303950899350781880266058424438209786802399133497282601120429285) (1174066419335767924756573875369851414854856661373125743477755649332528540839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1174066419335767924756573875369851414854856661373125743477755649332528540839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5870332096678839623782869376849257074274283306865628717388778246662642704195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1174066419335767924756573875369851414854856661373125743477755649332528540839 + (4539597964303950899350781880266058424438209786802399133497282601120429285 : Int) * 5) * (5870332096678839623782869376849257074274283306865628717388778246662642704195 : Int) = (1196764409157287679253327784771181706977047710307137739145242062338130687264 : Int) * 5 * 1174066419335767924756573875369851414854856661373125743477755649332528540839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH3)) = N3.frac (1196764409157287679253327784771181706977047710307137739145242062338130687264) (5870332096678839623782869376849257074274283306865628717388778246662642704195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5870332096678839623782869376849257074274283306865628717388778246662642704195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5870332096678839623782869376849257074274283306865628717388778246662642704195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1196764409157287679253327784771181706977047710307137739145242062338130687264 : Int) * 5870332096678839623782869376849257074274283306865628717388778246662642704195 = (1196764409157287679253327784771181706977047710307137739145242062338130687264 : Int) * 5870332096678839623782869376849257074274283306865628717388778246662642704195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH3)) = q11EdgeS002G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 2 3 q11EdgeS002G006082E0LogH3 q11EdgeS002G006082E0LogH2 q11EdgeS002G006082E0LogH3_exact hBridge32
theorem q11EdgeS002G006082E0LogH1_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 1 5 = q11EdgeS002G006082E0LogH1 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH1 = N3.frac (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921) (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH2 = N3.frac (1196764409157287679253327784771181706977047710307137739145242062338130687264) (5870332096678839623782869376849257074274283306865628717388778246662642704195) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5870332096678839623782869376849257074274283306865628717388778246662642704195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (1196764409157287679253327784771181706977047710307137739145242062338130687264 : Int) * (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) = (113453912158501430729751890462481578250855100289621658719080696376406565990966352199811164969396256 : Int) * 3576358653727142993479641 * 5870332096678839623782869376849257074274283306865628717388778246662642704195 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH2) = N3.frac (113453912158501430729751890462481578250855100289621658719080696376406565990966352199811164969396256) (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 + (113453912158501430729751890462481578250855100289621658719080696376406565990966352199811164969396256 : Int) * 3) * (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) = (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921 : Int) * 3 * 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH2)) = N3.frac (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921) (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921 : Int) * 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 = (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921 : Int) * 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH2)) = q11EdgeS002G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 1 4 q11EdgeS002G006082E0LogH2 q11EdgeS002G006082E0LogH1 q11EdgeS002G006082E0LogH2_exact hBridge32
theorem q11EdgeS002G006082E0LogH0_exact : hsum (q11EdgeS002G006082E0LogY ^ 2) 0 6 = q11EdgeS002G006082E0LogH0 := by
  have hBridge1 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt2 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge6 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge8 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E0LogH0 = N3.frac (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404) (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E0LogH1 = N3.frac (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921) (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995) := rfl
  have hInt19 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94800539931155718227929 : Int) * (7111591576895025265401017973812869361918638350115596908974030990218831562498881323386638686608660921 : Int) * (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) = (674182721259507504106011973228879563700689183827774350554449418153241317992115126623382424972436396372894233112321753062609 : Int) * 3576358653727142993479641 * 20994412994209571504013798250051163351003349749477925750764850881527274989523744913560482564917793995 := rfl
  have hBridge23 : ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH1) = N3.frac (674182721259507504106011973228879563700689183827774350554449418153241317992115126623382424972436396372894233112321753062609) (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 + (674182721259507504106011973228879563700689183827774350554449418153241317992115126623382424972436396372894233112321753062609 : Int) * 1) * (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) = (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404 : Int) * 1 * 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH1)) = N3.frac (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404) (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404 : Int) * 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 = (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404 : Int) * 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082E0LogY ^ 2) * q11EdgeS002G006082E0LogH1)) = q11EdgeS002G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 0 5 q11EdgeS002G006082E0LogH1 q11EdgeS002G006082E0LogH0 q11EdgeS002G006082E0LogH1_exact hBridge32
theorem q11EdgeS002G006082E0LogP0_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082E0LogP0 := by
  have hBridge1 : q11EdgeS002G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082E0LogP1_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082E0LogP1 := by
  have hBridge1 : q11EdgeS002G006082E0LogP1 = N3.frac (94800539931155718227929) (3576358653727142993479641) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94800539931155718227929 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP0 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94800539931155718227929 : Int) * 3576358653727142993479641 = (94800539931155718227929 : Int) * 3576358653727142993479641 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP0 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 0 q11EdgeS002G006082E0LogP0 q11EdgeS002G006082E0LogP1 q11EdgeS002G006082E0LogP0_exact hBridge19
theorem q11EdgeS002G006082E0LogP2_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082E0LogP2 := by
  have hBridge1 : q11EdgeS002G006082E0LogP2 = N3.frac (8987142371238649828930559696032307347995629041) (12790341220089022682927210272333679233841081488881) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP1 = N3.frac (94800539931155718227929) (3576358653727142993479641) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12790341220089022682927210272333679233841081488881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94800539931155718227929 : Int) * (94800539931155718227929 : Int) * (12790341220089022682927210272333679233841081488881 : Int) = (8987142371238649828930559696032307347995629041 : Int) * 3576358653727142993479641 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP1 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (8987142371238649828930559696032307347995629041) (12790341220089022682927210272333679233841081488881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12790341220089022682927210272333679233841081488881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12790341220089022682927210272333679233841081488881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8987142371238649828930559696032307347995629041 : Int) * 12790341220089022682927210272333679233841081488881 = (8987142371238649828930559696032307347995629041 : Int) * 12790341220089022682927210272333679233841081488881 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP1 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 1 q11EdgeS002G006082E0LogP1 q11EdgeS002G006082E0LogP2 q11EdgeS002G006082E0LogP1_exact hBridge19
theorem q11EdgeS002G006082E0LogP3_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082E0LogP3 := by
  have hBridge1 : q11EdgeS002G006082E0LogP3 = N3.frac (851985949231591110922252757098005600762784643507346701055302169686089) (45742847506588360704801579559864340838500908884667236758873596727241371721) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP2 = N3.frac (8987142371238649828930559696032307347995629041) (12790341220089022682927210272333679233841081488881) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (12790341220089022682927210272333679233841081488881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45742847506588360704801579559864340838500908884667236758873596727241371721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8987142371238649828930559696032307347995629041 : Int) * (94800539931155718227929 : Int) * (45742847506588360704801579559864340838500908884667236758873596727241371721 : Int) = (851985949231591110922252757098005600762784643507346701055302169686089 : Int) * 12790341220089022682927210272333679233841081488881 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP2 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (851985949231591110922252757098005600762784643507346701055302169686089) (45742847506588360704801579559864340838500908884667236758873596727241371721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45742847506588360704801579559864340838500908884667236758873596727241371721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45742847506588360704801579559864340838500908884667236758873596727241371721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (851985949231591110922252757098005600762784643507346701055302169686089 : Int) * 45742847506588360704801579559864340838500908884667236758873596727241371721 = (851985949231591110922252757098005600762784643507346701055302169686089 : Int) * 45742847506588360704801579559864340838500908884667236758873596727241371721 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP2 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 2 q11EdgeS002G006082E0LogP2 q11EdgeS002G006082E0LogP3 q11EdgeS002G006082E0LogP2_exact hBridge19
theorem q11EdgeS002G006082E0LogP4_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082E0LogP4 := by
  have hBridge1 : q11EdgeS002G006082E0LogP4 = N3.frac (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681) (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP3 = N3.frac (851985949231591110922252757098005600762784643507346701055302169686089) (45742847506588360704801579559864340838500908884667236758873596727241371721) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (45742847506588360704801579559864340838500908884667236758873596727241371721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (851985949231591110922252757098005600762784643507346701055302169686089 : Int) * (94800539931155718227929 : Int) * (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 : Int) = (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681 : Int) * 45742847506588360704801579559864340838500908884667236758873596727241371721 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP3 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681) (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681 : Int) * 163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 = (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681 : Int) * 163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP3 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 3 q11EdgeS002G006082E0LogP3 q11EdgeS002G006082E0LogP4 q11EdgeS002G006082E0LogP3_exact hBridge19
theorem q11EdgeS002G006082E0LogP5_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082E0LogP5 := by
  have hBridge1 : q11EdgeS002G006082E0LogP5 = N3.frac (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649) (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP4 = N3.frac (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681) (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80768728000913061619884423062762245311801945564302718700632711200177973747813005641282579681 : Int) * (94800539931155718227929 : Int) * (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 : Int) = (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649 : Int) * 163592828526308349381925700649749324813013114930996824031933902972939805113172038287484279726632161 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP4 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649) (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649 : Int) * 585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 = (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649 : Int) * 585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP4 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 4 q11EdgeS002G006082E0LogP4 q11EdgeS002G006082E0LogP5 q11EdgeS002G006082E0LogP4_exact hBridge19
theorem q11EdgeS002G006082E0LogP6_exact : (q11EdgeS002G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082E0LogP6 := by
  have hBridge1 : q11EdgeS002G006082E0LogP6 = N3.frac (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921) (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841) := rfl
  have hBridge2 : q11EdgeS002G006082E0LogP5 = N3.frac (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649) (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201) := rfl
  have hBridge3 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hInt4 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge8 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge10 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge9.trans hBridge8
  have hInt11 : (585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7656919024039213665751698376815727940389821761619967199384279514373842429825399110078964781081049545565663062110649 : Int) * (94800539931155718227929 : Int) * (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 : Int) = (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921 : Int) * 585066627987763482504618641599468937155904054315563927183941604780028690326042320461764146110372266757558911771959449334201 * 3576358653727142993479641 := rfl
  have hBridge15 : (q11EdgeS002G006082E0LogP5 * (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921) (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921 : Int) * 2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 = (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921 : Int) * 2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 := rfl
  have hBridge19 : (q11EdgeS002G006082E0LogP5 * (q11EdgeS002G006082E0LogY ^ 2)) = q11EdgeS002G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0LogY ^ 2) 5 q11EdgeS002G006082E0LogP5 q11EdgeS002G006082E0LogP6 q11EdgeS002G006082E0LogP5_exact hBridge19
def q11EdgeS002G006082E0LogPositive : QI := ⟨((240641162001 : Rat) / 137438953472), ((1925129296265 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082E0LogPositive_exact : logPos q11EdgeS002G006082E0LogArgument q11EdgeS002G006082E0LogK = q11EdgeS002G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082E0LogArgument q11EdgeS002G006082E0LogK q11EdgeS002G006082E0LogDown q11EdgeS002G006082E0LogUp q11EdgeS002G006082E0LogY q11EdgeS002G006082E0LogH0 q11EdgeS002G006082E0LogP6 q11EdgeS002G006082E0LogPositive
    q11EdgeS002G006082E0LogDown_exact q11EdgeS002G006082E0LogUp_exact q11EdgeS002G006082E0LogY_exact q11EdgeS002G006082E0LogH0_exact q11EdgeS002G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0LogDown = N3.frac (791614664603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082E0LogUp = N3.frac (197903666151) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082E0LogY = N3.frac (-307896963173) (1891126292379) := rfl
  have hBridge7 : q11EdgeS002G006082E0LogH0 = N3.frac (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404) (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795) := rfl
  have hBridge8 : q11EdgeS002G006082E0LogP6 = N3.frac (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921) (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791614664603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791614664602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891126292379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891126292378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307896963173 : Int) * 1 < (0 : Int) * 1891126292379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307896963172 rfl
  have hBridge16 : q11EdgeS002G006082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082E0LogY) = N3.frac (307896963173) (1891126292379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307896963173) (1891126292379))
  have hInt18 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307896963173 : Int) * (75757733313022487758865404311827393165375042820991811672493622031590256576500879585883114509136877296926287910513784417618404 : Int) * (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) = (-23325576023949640194812224695662474281772071458188213869860320279737926671760512379056760798702259081107933054879057800340314988755035892 : Int) * 1891126292379 * 75083550591762980254759392338598513601674353637164037321939172613437015258508764459259732084164440900553393677401462664555795 := rfl
  have hBridge22 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0) = N3.frac (-23325576023949640194812224695662474281772071458188213869860320279737926671760512379056760798702259081107933054879057800340314988755035892) (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23325576023949640194812224695662474281772071458188213869860320279737926671760512379056760798702259081107933054879057800340314988755035892 : Int) * (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) = (-46651152047899280389624449391324948563544142916376427739720640559475853343521024758113521597404518162215866109758115600680629977510071784 : Int) * 1 * 141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) = N3.frac (-46651152047899280389624449391324948563544142916376427739720640559475853343521024758113521597404518162215866109758115600680629977510071784) (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3957007968535332016170461329383068107382996782355785081760898649514873180890542223801697755105596615995122764568731314069141537801961220485360412557729235769739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307896963173 : Int) * (725880057688055345891754003606224755830717536471080139722327251072693962756443525120255847978313380790755787562271249456766981124800115921 : Int) * (3957007968535332016170461329383068107382996782355785081760898649514873180890542223801697755105596615995122764568731314069141537801961220485360412557729235769739 : Int) = (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 1891126292379 * 2092408098010997008032868839908556893490460614738732905721200177913098525871204947795475459388891737161006482471721596271032676655970174641698501841 := rfl
  have hBridge32 : ((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) = N3.frac (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333) (3957007968535332016170461329383068107382996782355785081760898649514873180890542223801697755105596615995122764568731314069141537801961220485360412557729235769739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891126292379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307896963173 : Int) * (-307896963173 : Int) * (3576358653727142993479641 : Int) = (94800539931155718227929 : Int) * 1891126292379 * 1891126292379 := rfl
  have hBridge37 : (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) = N3.frac (94800539931155718227929) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082E0LogY ^ 2) = (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogY) := pow_two q11EdgeS002G006082E0LogY
  have hBridge39 : (q11EdgeS002G006082E0LogY ^ 2) = N3.frac (94800539931155718227929) (3576358653727142993479641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3576358653727142993479641 - (94800539931155718227929 : Int) * 1) * (3576358653727142993479641 : Int) = (3481558113795987275251712 : Int) * 1 * 3576358653727142993479641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2)) = N3.frac (3481558113795987275251712) (3576358653727142993479641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3957007968535332016170461329383068107382996782355785081760898649514873180890542223801697755105596615995122764568731314069141537801961220485360412557729235769739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3576358653727142993479641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3852117344230050789079062778326255798713908434149690983570734141943836566590327507298462438471566283675079856987500364127312300085032479600003872357364896104448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3481558113795987275251712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 3576358653727142993479641 * (3852117344230050789079062778326255798713908434149690983570734141943836566590327507298462438471566283675079856987500364127312300085032479600003872357364896104448 : Int) = (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 3957007968535332016170461329383068107382996782355785081760898649514873180890542223801697755105596615995122764568731314069141537801961220485360412557729235769739 * (3481558113795987275251712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))) = N3.frac (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333) (3852117344230050789079062778326255798713908434149690983570734141943836566590327507298462438471566283675079856987500364127312300085032479600003872357364896104448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3852117344230050789079062778326255798713908434149690983570734141943836566590327507298462438471566283675079856987500364127312300085032479600003872357364896104448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * (1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 : Int) = (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 1 * 3852117344230050789079062778326255798713908434149690983570734141943836566590327507298462438471566283675079856987500364127312300085032479600003872357364896104448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2)))) = N3.frac (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333) (1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G006082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G006082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197903666151 : Int) * 1099511627776 - (791614664603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791614664603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791614664603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791614664603 : Int) = (1 : Int) * 1099511627776 * (791614664603 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) / q11EdgeS002G006082E0LogDown) = N3.frac (1) (791614664603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46651152047899280389624449391324948563544142916376427739720640559475853343521024758113521597404518162215866109758115600680629977510071784 : Int) * 1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 - (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305) * (15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760 : Int) = (-4972000928193614360308714600887218309764975239329540784402149037762550637539422648210955653104629609332929906074149855929001058876621263602063304618455894992133 : Int) * 141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 * 1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) = N3.frac (-4972000928193614360308714600887218309764975239329540784402149037762550637539422648210955653104629609332929906074149855929001058876621263602063304618455894992133) (15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4972000928193614360308714600887218309764975239329540784402149037762550637539422648210955653104629609332929906074149855929001058876621263602063304618455894992133 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760) * (1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000 : Int) = (2526936480666874894104865700381347905245240256861723339836377774029005340513670144439174627431396907682533812341667817397645424551653486873231416580357983113835499216911907851 : Int) * 15133318138046628099953460914853147780661783134159500292599312700493643654462000921529673865424010400152099438165180001928726893191199027000015212832504948981760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogK : Rat) * L2.lo)) = N3.frac (2526936480666874894104865700381347905245240256861723339836377774029005340513670144439174627431396907682533812341667817397645424551653486873231416580357983113835499216911907851) (1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46651152047899280389624449391324948563544142916376427739720640559475853343521024758113521597404518162215866109758115600680629977510071784 : Int) * 1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 + (223496265389994292356019159292721092839571354349001446159617088069383577796720125622405715221316641507984460341897242338226879443024967408714267977333 : Int) * 141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305) * (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) = (-34804006472770711329261630047048420646155506462953936512424884186779974775143764979837475753267778590985678776640758353894310754931392106481696717370621787438301 : Int) * 141992476649251796266330514502020825200574822040381319324873607899012038461863729964316063931298769498415003234470208487932994775328786305 * 1926058672115025394539531389163127899356954217074845491785367070971918283295163753649231219235783141837539928493750182063656150042516239800001936178682448052224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) = N3.frac (-34804006472770711329261630047048420646155506462953936512424884186779974775143764979837475753267778590985678776640758353894310754931392106481696717370621787438301) (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791614664603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34804006472770711329261630047048420646155506462953936512424884186779974775143764979837475753267778590985678776640758353894310754931392106481696717370621787438301 : Int) * 791614664603 + (1 : Int) * 105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320) * (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) = (-34804006472636892147148003321855319231964760898761592411619883170196002581441046667410541145526269966544837983596482840244328488707781850419662211168506639088861 : Int) * 105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 * 791614664603 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) / q11EdgeS002G006082E0LogDown)) = N3.frac (-34804006472636892147148003321855319231964760898761592411619883170196002581441046667410541145526269966544837983596482840244328488707781850419662211168506639088861) (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34804006472636892147148003321855319231964760898761592411619883170196002581441046667410541145526269966544837983596482840244328488707781850419662211168506639088861 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320) * (10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000 : Int) = (17688555367025455379733472302462505951196613482121448333554070834596241251267609635644736588696970976738570666007503271136342470193601440472247085282257221272773016867691617203 : Int) * 105933226966326396699674226403972034464632481939116502048195188903455505581234006450707717057968072801064696067156260013501088252338393189000106489827534642872320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) / q11EdgeS002G006082E0LogDown)) + ((q11EdgeS002G006082E0LogK : Rat) * L2.hi)) = N3.frac (17688555367025455379733472302462505951196613482121448333554070834596241251267609635644736588696970976738570666007503271136342470193601440472247085282257221272773016867691617203) (10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925129296008 : Int) * 1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000 ≤ (2526936480666874894104865700381347905245240256861723339836377774029005340513670144439174627431396907682533812341667817397645424551653486873231416580357983113835499216911907851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99026006544402124497009140314381354263610609418248101635940087166899166235572708784094631650678240672782427423776730542354624883565296363820309403583042680385109250724069376 rfl
  have hInt115 : (2526936480666874894104865700381347905245240256861723339836377774029005340513670144439174627431396907682533812341667817397645424551653486873231416580357983113835499216911907851 : Int) * 1099511627776 < ((1925129296008 : Int)+1) * 1443225683025992212291093913541140344682863534370374707469874639558185925909233181145636927168274917617044395271795273011086167639846708965302964480638976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344199676481590087794084773226758990419252924952126605833934552391286759673660472361542295517596676944261967848018542468731542756281412601482655077055933319614890749275930623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogK : Rat) * L2.lo))) = N3.frac (1925129296008) 1099511627776 := root129_rdn_cert (1925129296008 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925129296265 : Int)-1) * 10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000 < (17688555367025455379733472302462505951196613482121448333554070834596241251267609635644736588696970976738570666007503271136342470193601440472247085282257221272773016867691617203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6345736120319514081836327808619413466550472498466620827462181929669265360840241630364360221571696936857572098766123382227709226947949662007628933650174637565914854460414230527 rfl
  have hInt119 : (17688555367025455379733472302462505951196613482121448333554070834596241251267609635644736588696970976738570666007503271136342470193601440472247085282257221272773016867691617203 : Int) * 1099511627776 ≤ (1925129296265 : Int) * 10102579781181945486037657394787982412780044740592622952289122476907301481364632268019458490177924423319310766902566911077603173478926962757120751364472832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3756843660862431404201329586168568946229572242126002124826940547238036120524390637655098268606227486461738668136443528849893946530977300749491817714298194434085145539585769472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) / q11EdgeS002G006082E0LogDown)) + ((q11EdgeS002G006082E0LogK : Rat) * L2.hi))) = N3.frac (1925129296265) 1099511627776 := root129_rup_cert (1925129296265 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082E0LogPositive.lo = N3.frac (240641162001) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G006082E0LogPositive.hi = N3.frac (1925129296265) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925129296008 : Int) * 137438953472 = (240641162001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogK : Rat) * L2.lo))) = q11EdgeS002G006082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925129296265 : Int) * 1099511627776 = (1925129296265 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082E0LogY * q11EdgeS002G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E0LogY) * q11EdgeS002G006082E0LogP6) / ((1 : Rat) - (q11EdgeS002G006082E0LogY ^ 2))))) + ((q11EdgeS002G006082E0LogUp - q11EdgeS002G006082E0LogDown) / q11EdgeS002G006082E0LogDown)) + ((q11EdgeS002G006082E0LogK : Rat) * L2.hi))) = q11EdgeS002G006082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082E0LogValue : QI := ⟨((240641162001 : Rat) / 137438953472), ((1925129296265 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082E0LogValue_exact : logI q11EdgeS002G006082E0LogArgument = q11EdgeS002G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082E0LogArgument q11EdgeS002G006082E0LogK q11EdgeS002G006082E0LogPositive q11EdgeS002G006082E0LogValue q11EdgeS002G006082E0LogK_exact q11EdgeS002G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0LogArgument = N3.frac (9079250939634073689739283755682414697342961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (9079250939634073689739283755682414697342961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9079250939634073689739283755682414697342960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082E0LogPositive.lo = N3.frac (240641162001) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G006082E0LogPositive.hi = N3.frac (1925129296265) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082E0LogValue.lo = N3.frac (240641162001) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G006082E0LogValue.hi = N3.frac (1925129296265) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240641162001 : Int) * 137438953472 = (240641162001 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G006082E0LogPositive.lo = q11EdgeS002G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925129296265 : Int) * 1099511627776 = (1925129296265 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082E0LogPositive.hi = q11EdgeS002G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082E0AtanMagnitude : Rat := ((3007171165693690058969 : Rat) / 190190745975000000000)
def q11EdgeS002G006082E0AtanReduced : Rat := ((190190745975000000000 : Rat) / 3007171165693690058969)
def q11EdgeS002G006082E0AtanRatio : Rat := ((190190745975000000000 : Rat) / 3007171165693690058969)
def q11EdgeS002G006082E0AtanDown : Rat := ((17384854833 : Rat) / 274877906944)
def q11EdgeS002G006082E0AtanUp : Rat := ((69539419333 : Rat) / 1099511627776)
def q11EdgeS002G006082E0AtanIndex : Nat := 0
theorem q11EdgeS002G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082E0AtanArgument = q11EdgeS002G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082E0AtanArgument = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (3007171165693690058969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007171165693690058969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082E0AtanMagnitude = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007171165693690058969 : Int) * 190190745975000000000 = (3007171165693690058969 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082E0AtanArgument = q11EdgeS002G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082E0AtanMagnitude = q11EdgeS002G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G006082E0AtanMagnitude = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (3007171165693690058969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2816980419718690058968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (3007171165693690058969 : Int) = (190190745975000000000 : Int) * 1 * (3007171165693690058969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082E0AtanMagnitude) = N3.frac (190190745975000000000) (3007171165693690058969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082E0AtanReduced = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hInt14 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 3007171165693690058969 = (190190745975000000000 : Int) * 3007171165693690058969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082E0AtanMagnitude) = q11EdgeS002G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082E0AtanIndex_exact : atIdx q11EdgeS002G006082E0AtanReduced = q11EdgeS002G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G006082E0AtanReduced = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007171165693690058969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007171165693690058968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 3007171165693690058969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485645197893690058968 rfl
  have hBridge13 : q11EdgeS002G006082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082E0AtanIndex]
theorem q11EdgeS002G006082E0AtanRatio_exact : (q11EdgeS002G006082E0AtanReduced - (q11EdgeS002G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082E0AtanReduced * ((q11EdgeS002G006082E0AtanIndex : Rat) / 4)) = q11EdgeS002G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G006082E0AtanReduced = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 3007171165693690058969) * (3007171165693690058969 : Int) = (190190745975000000000 : Int) * 3007171165693690058969 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082E0AtanReduced - ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (3007171165693690058969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007171165693690058969 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082E0AtanReduced * ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082E0AtanReduced * ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (3007171165693690058969 : Int) = (190190745975000000000 : Int) * 3007171165693690058969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082E0AtanReduced - ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082E0AtanReduced * ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (3007171165693690058969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082E0AtanRatio = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hInt35 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007171165693690058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 3007171165693690058969 = (190190745975000000000 : Int) * 3007171165693690058969 := rfl
  have hBridge38 : ((q11EdgeS002G006082E0AtanReduced - ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082E0AtanReduced * ((q11EdgeS002G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082E0AtanDown_exact : rdn q11EdgeS002G006082E0AtanRatio = q11EdgeS002G006082E0AtanDown := by
  have hBridge1 : q11EdgeS002G006082E0AtanRatio = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hInt2 : 0 < (3007171165693690058969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69539419332 : Int) * 3007171165693690058969 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631204524514901411292 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((69539419332 : Int)+1) * 3007171165693690058969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375966641178788647676 rfl
  have hBridge5 : (rdn q11EdgeS002G006082E0AtanRatio) = N3.frac (69539419332) 1099511627776 := root129_rdn_cert (69539419332 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69539419332 : Int) * 274877906944 = (17384854833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082E0AtanRatio) = q11EdgeS002G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082E0AtanUp_exact : rup q11EdgeS002G006082E0AtanRatio = q11EdgeS002G006082E0AtanUp := by
  have hBridge1 : q11EdgeS002G006082E0AtanRatio = N3.frac (190190745975000000000) (3007171165693690058969) := rfl
  have hInt2 : 0 < (3007171165693690058969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69539419333 : Int)-1) * 3007171165693690058969 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631204524514901411291 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (69539419333 : Int) * 3007171165693690058969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2375966641178788647677 rfl
  have hBridge5 : (rup q11EdgeS002G006082E0AtanRatio) = N3.frac (69539419333) 1099511627776 := root129_rup_cert (69539419333 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082E0AtanUp = N3.frac (69539419333) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69539419333 : Int) * 1099511627776 = (69539419333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082E0AtanRatio) = q11EdgeS002G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082E0AtanH0 : Rat := ((946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G006082E0AtanH1 : Rat := ((12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G006082E0AtanH2 : Rat := ((33120049019231344023481764691196758359824477961717005386088553433205117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G006082E0AtanH3 : Rat := ((62604162428897826208837149486224539894343781191 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G006082E0AtanH4 : Rat := ((828416402386977206489495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082E0AtanP1 : Rat := ((302233177564483457889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G006082E0AtanP2 : Rat := ((91344893620724587002117940936322436336321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G006082E0AtanP3 : Rat := ((27607457453281306383192483162560044096646491543996538644686369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G006082E0AtanP4 : Rat := ((8343889590581491349654321085367270547263868378509042007182000184263892109023815041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G006082E0AtanP5 : Rat := ((2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G006082E0AtanP6 : Rat := ((762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G006082E0AtanH6_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 6 0 = q11EdgeS002G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082E0AtanH5_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 5 1 = q11EdgeS002G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-302233177564483457889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH6)) = q11EdgeS002G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 5 0 q11EdgeS002G006082E0AtanH6 q11EdgeS002G006082E0AtanH5 q11EdgeS002G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_65cef68375489ee7 : q11EdgeS002G006082E0AtanH4 = N3.frac (828416402386977206489495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanH4_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 4 2 = q11EdgeS002G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH4 = N3.frac (828416402386977206489495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_65cef68375489ee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-302233177564483457889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-302233177564483457889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH5) = N3.frac (-302233177564483457889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-302233177564483457889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828416402386977206489495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH5)) = N3.frac (828416402386977206489495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828416402386977206489495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828416402386977206489495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH5)) = q11EdgeS002G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 4 1 q11EdgeS002G006082E0AtanH5 q11EdgeS002G006082E0AtanH4 q11EdgeS002G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_156dabed20c6b98b : q11EdgeS002G006082E0AtanH3 = N3.frac (62604162428897826208837149486224539894343781191) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanH3_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 3 3 = q11EdgeS002G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH3 = N3.frac (62604162428897826208837149486224539894343781191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_156dabed20c6b98b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH4 = N3.frac (828416402386977206489495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_65cef68375489ee7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-302233177564483457889 : Int) * (828416402386977206489495 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-27819435737772651103919024221892300928152895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH4) = N3.frac (-27819435737772651103919024221892300928152895) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-27819435737772651103919024221892300928152895 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62604162428897826208837149486224539894343781191 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH4)) = N3.frac (62604162428897826208837149486224539894343781191) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62604162428897826208837149486224539894343781191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62604162428897826208837149486224539894343781191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH4)) = q11EdgeS002G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 3 2 q11EdgeS002G006082E0AtanH4 q11EdgeS002G006082E0AtanH3 q11EdgeS002G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c1b486fa450a6b5 : q11EdgeS002G006082E0AtanH2 = N3.frac (33120049019231344023481764691196758359824477961717005386088553433205117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanH2_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 2 4 = q11EdgeS002G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH2 = N3.frac (33120049019231344023481764691196758359824477961717005386088553433205117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c1b486fa450a6b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH3 = N3.frac (62604162428897826208837149486224539894343781191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_156dabed20c6b98b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-302233177564483457889 : Int) * (62604162428897826208837149486224539894343781191 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-18921054939648840709599579202285326019296793370595982126218878765799 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH3) = N3.frac (-18921054939648840709599579202285326019296793370595982126218878765799) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-18921054939648840709599579202285326019296793370595982126218878765799 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33120049019231344023481764691196758359824477961717005386088553433205117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH3)) = N3.frac (33120049019231344023481764691196758359824477961717005386088553433205117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33120049019231344023481764691196758359824477961717005386088553433205117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33120049019231344023481764691196758359824477961717005386088553433205117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH3)) = q11EdgeS002G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 2 3 q11EdgeS002G006082E0AtanH3 q11EdgeS002G006082E0AtanH2 q11EdgeS002G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c76fe78052537521 : q11EdgeS002G006082E0AtanH1 = N3.frac (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanH1_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 1 5 = q11EdgeS002G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH1 = N3.frac (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c76fe78052537521
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH2 = N3.frac (33120049019231344023481764691196758359824477961717005386088553433205117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c1b486fa450a6b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-302233177564483457889 : Int) * (33120049019231344023481764691196758359824477961717005386088553433205117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-10009977656173742998025748479414760757413633573357504327697944871445143941904276036368818013 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH2) = N3.frac (-10009977656173742998025748479414760757413633573357504327697944871445143941904276036368818013) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-10009977656173742998025748479414760757413633573357504327697944871445143941904276036368818013 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH2)) = N3.frac (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH2)) = q11EdgeS002G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 1 4 q11EdgeS002G006082E0AtanH2 q11EdgeS002G006082E0AtanH1 q11EdgeS002G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6375fb11ec96d036 : q11EdgeS002G006082E0AtanH0 = N3.frac (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanH0_exact : hsum (-q11EdgeS002G006082E0AtanDown ^ 2) 0 6 = q11EdgeS002G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge8 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (-302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E0AtanH0 = N3.frac (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6375fb11ec96d036
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E0AtanH1 = N3.frac (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c76fe78052537521
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-302233177564483457889 : Int) * (12518111681251913062419548195163525189804804404262094790935531333408653374716441281980621382121 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1261129556843947996752207538633294104903076589970565429467586784705708936362781709620634024155136697628517493667523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH1) = N3.frac (-1261129556843947996752207538633294104903076589970565429467586784705708936362781709620634024155136697628517493667523) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1261129556843947996752207538633294104903076589970565429467586784705708936362781709620634024155136697628517493667523 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH1)) = N3.frac (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082E0AtanDown ^ 2)) * q11EdgeS002G006082E0AtanH1)) = q11EdgeS002G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E0AtanDown ^ 2) 0 5 q11EdgeS002G006082E0AtanH1 q11EdgeS002G006082E0AtanH0 q11EdgeS002G006082E0AtanH1_exact hBridge33
theorem q11EdgeS002G006082E0AtanP0_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23ad2a81ea78a738 : q11EdgeS002G006082E0AtanP1 = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP1_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP1 = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_23ad2a81ea78a738
  have hBridge2 : q11EdgeS002G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP0 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302233177564483457889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (302233177564483457889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP0 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 0 q11EdgeS002G006082E0AtanP0 q11EdgeS002G006082E0AtanP1 q11EdgeS002G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8fb254de7c59ef8 : q11EdgeS002G006082E0AtanP2 = N3.frac (91344893620724587002117940936322436336321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP2_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP2 = N3.frac (91344893620724587002117940936322436336321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c8fb254de7c59ef8
  have hBridge2 : q11EdgeS002G006082E0AtanP1 = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_23ad2a81ea78a738
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302233177564483457889 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (91344893620724587002117940936322436336321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP1 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (91344893620724587002117940936322436336321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91344893620724587002117940936322436336321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (91344893620724587002117940936322436336321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP1 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 1 q11EdgeS002G006082E0AtanP1 q11EdgeS002G006082E0AtanP2 q11EdgeS002G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22c9e670b658c2c4 : q11EdgeS002G006082E0AtanP3 = N3.frac (27607457453281306383192483162560044096646491543996538644686369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP3_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP3 = N3.frac (27607457453281306383192483162560044096646491543996538644686369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22c9e670b658c2c4
  have hBridge2 : q11EdgeS002G006082E0AtanP2 = N3.frac (91344893620724587002117940936322436336321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c8fb254de7c59ef8
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91344893620724587002117940936322436336321 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (27607457453281306383192483162560044096646491543996538644686369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP2 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (27607457453281306383192483162560044096646491543996538644686369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27607457453281306383192483162560044096646491543996538644686369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (27607457453281306383192483162560044096646491543996538644686369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP2 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 2 q11EdgeS002G006082E0AtanP2 q11EdgeS002G006082E0AtanP3 q11EdgeS002G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_944598a6f67de618 : q11EdgeS002G006082E0AtanP4 = N3.frac (8343889590581491349654321085367270547263868378509042007182000184263892109023815041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP4_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP4 = N3.frac (8343889590581491349654321085367270547263868378509042007182000184263892109023815041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_944598a6f67de618
  have hBridge2 : q11EdgeS002G006082E0AtanP3 = N3.frac (27607457453281306383192483162560044096646491543996538644686369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22c9e670b658c2c4
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27607457453281306383192483162560044096646491543996538644686369 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8343889590581491349654321085367270547263868378509042007182000184263892109023815041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP3 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (8343889590581491349654321085367270547263868378509042007182000184263892109023815041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8343889590581491349654321085367270547263868378509042007182000184263892109023815041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8343889590581491349654321085367270547263868378509042007182000184263892109023815041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP3 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 3 q11EdgeS002G006082E0AtanP3 q11EdgeS002G006082E0AtanP4 q11EdgeS002G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3529e19a69c123a7 : q11EdgeS002G006082E0AtanP5 = N3.frac (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP5_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP5 = N3.frac (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3529e19a69c123a7
  have hBridge2 : q11EdgeS002G006082E0AtanP4 = N3.frac (8343889590581491349654321085367270547263868378509042007182000184263892109023815041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_944598a6f67de618
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8343889590581491349654321085367270547263868378509042007182000184263892109023815041 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP4 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP4 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 4 q11EdgeS002G006082E0AtanP4 q11EdgeS002G006082E0AtanP5 q11EdgeS002G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29f865eaef94aa41 : q11EdgeS002G006082E0AtanP6 = N3.frac (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanP6_exact : (q11EdgeS002G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G006082E0AtanP6 = N3.frac (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_29f865eaef94aa41
  have hBridge2 : q11EdgeS002G006082E0AtanP5 = N3.frac (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3529e19a69c123a7
  have hBridge3 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17384854833 : Int) * (17384854833 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302233177564483457889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E0AtanDown ^ 2) = (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanDown) := pow_two q11EdgeS002G006082E0AtanDown
  have hBridge10 : (q11EdgeS002G006082E0AtanDown ^ 2) = N3.frac (302233177564483457889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2521800264208661056339516036704051120416888035411920119068420259371514155068214970289199351594448308449 : Int) * (302233177564483457889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E0AtanP5 * (q11EdgeS002G006082E0AtanDown ^ 2)) = N3.frac (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E0AtanP5 * (q11EdgeS002G006082E0AtanDown ^ 2)) = q11EdgeS002G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E0AtanDown ^ 2) 5 q11EdgeS002G006082E0AtanP5 q11EdgeS002G006082E0AtanP6 q11EdgeS002G006082E0AtanP5_exact hBridge19
def q11EdgeS002G006082E0AtanSeries : QI := ⟨((16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Rat) / (5005 * 2 ^ 494)), ((16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G006082E0AtanShifted : QI := ⟨((16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Rat) / (5005 * 2 ^ 494)), ((16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G006082E0AtanPositive : QI := ⟨((7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G006082E0AtanValue : QI := ⟨((1657661904705 : Rat) / 1099511627776), ((1657661904707 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_16d1a02860636b32 : q11EdgeS002G006082E0AtanSeries.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24958192674bfb35 : q11EdgeS002G006082E0AtanSeries.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanSeries_exact : atser q11EdgeS002G006082E0AtanRatio = q11EdgeS002G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082E0AtanRatio q11EdgeS002G006082E0AtanDown q11EdgeS002G006082E0AtanUp q11EdgeS002G006082E0AtanH0 q11EdgeS002G006082E0AtanP6 q11EdgeS002G006082E0AtanSeries
    q11EdgeS002G006082E0AtanDown_exact q11EdgeS002G006082E0AtanUp_exact q11EdgeS002G006082E0AtanH0_exact q11EdgeS002G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0AtanDown = N3.frac (17384854833) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G006082E0AtanUp = N3.frac (69539419333) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082E0AtanH0 = N3.frac (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6375fb11ec96d036
  have hBridge7 : q11EdgeS002G006082E0AtanP6 = N3.frac (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_29f865eaef94aa41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (17384854833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17384854833 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17384854833 : Int) * (946849644543898208048712194871072413079828149605604245018038223254956971190288848627535147734013145909280968523090237 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (16460843619073320842855693700430401052423822821480436002887157977732671691804534852728409829961027438146497425183566178804565421 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) = N3.frac (16460843619073320842855693700430401052423822821480436002887157977732671691804534852728409829961027438146497425183566178804565421) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17384854833 : Int) * (762171707034737555219566719720815436085477054383382806718139486661807219777431830348081469922372776162108079201558374404161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) = N3.frac (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat)) = N3.frac (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16460843619073320842855693700430401052423822821480436002887157977732671691804534852728409829961027438146497425183566178804565421 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) - ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat))) = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16460843619073320842855693700430401052423822821480436002887157977732671691804534852728409829961027438146497425183566178804565421 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13250244484618717285745488863504374644731608370007556422262952123460658281261978940154880214657706492489451832175558886391801856160113 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16168700326785873285359634607893081593264472248406441915055839274641549522287708805511447471820163824274593697463439213901535736484669720423833720494833 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) + ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat))) = N3.frac (16168700326785873285359634607893081593264472248406441915055839274641549522287708805511447471820163824274593697463439213901535736484669720423833720494833) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69539419333 : Int) * 274877906944 - (17384854833 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G006082E0AtanUp - q11EdgeS002G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((16168700326785873285359634607893081593264472248406441915055839274641549522287708805511447471820163824274593697463439213901535736484669720423833720494833 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) + ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G006082E0AtanUp - q11EdgeS002G006082E0AtanDown)) = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082E0AtanSeries.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16d1a02860636b32
  have hBridge52 : q11EdgeS002G006082E0AtanSeries.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24958192674bfb35
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) - ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat))) = q11EdgeS002G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanH0) + ((q11EdgeS002G006082E0AtanDown * q11EdgeS002G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G006082E0AtanUp - q11EdgeS002G006082E0AtanDown)) = q11EdgeS002G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dbb6c56f5a5a0e85 : q11EdgeS002G006082E0AtanShifted.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_471b77caf0681e4b : q11EdgeS002G006082E0AtanShifted.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanShifted_exact : atanS q11EdgeS002G006082E0AtanReduced = q11EdgeS002G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082E0AtanReduced q11EdgeS002G006082E0AtanRatio q11EdgeS002G006082E0AtanIndex q11EdgeS002G006082E0AtanSeries q11EdgeS002G006082E0AtanShifted
    q11EdgeS002G006082E0AtanIndex_exact q11EdgeS002G006082E0AtanRatio_exact q11EdgeS002G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0AtanSeries.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16d1a02860636b32
  have hBridge5 : q11EdgeS002G006082E0AtanSeries.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24958192674bfb35
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082E0AtanSeries.lo) = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082E0AtanSeries.hi) = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082E0AtanShifted.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbb6c56f5a5a0e85
  have hBridge17 : q11EdgeS002G006082E0AtanShifted.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_471b77caf0681e4b
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082E0AtanSeries.lo) = q11EdgeS002G006082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082E0AtanSeries.hi) = q11EdgeS002G006082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ba36b128e9b2d2c5 : q11EdgeS002G006082E0AtanPositive.lo = N3.frac (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df6bf8d1dee66f64 : q11EdgeS002G006082E0AtanPositive.hi = N3.frac (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E0AtanPositive_exact : atanP q11EdgeS002G006082E0AtanMagnitude = q11EdgeS002G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082E0AtanMagnitude q11EdgeS002G006082E0AtanReduced q11EdgeS002G006082E0AtanShifted q11EdgeS002G006082E0AtanPositive
    q11EdgeS002G006082E0AtanReduced_exact q11EdgeS002G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0AtanMagnitude = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (3007171165693690058969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2816980419718690058968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082E0AtanShifted.lo = N3.frac (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbb6c56f5a5a0e85
  have hBridge24 : q11EdgeS002G006082E0AtanShifted.hi = N3.frac (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_471b77caf0681e4b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (16168700327018694265526003407073840995407157860850600315711200995710916462889251182279931094620009341639226442783862664822454918600339524017511567104753 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082E0AtanShifted.hi) = N3.frac (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (16168700326785863082671381451480771569238047350037965471717394368823104379814573740804570900096379905016828411029439997023624961304327198736404477207823 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082E0AtanShifted.lo) = N3.frac (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082E0AtanPositive.lo = N3.frac (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba36b128e9b2d2c5
  have hBridge46 : q11EdgeS002G006082E0AtanPositive.hi = N3.frac (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df6bf8d1dee66f64
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082E0AtanShifted.hi) = q11EdgeS002G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082E0AtanShifted.lo) = q11EdgeS002G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082E0AtanValue_exact : atanI q11EdgeS002G006082E0AtanArgument = q11EdgeS002G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082E0AtanArgument q11EdgeS002G006082E0AtanMagnitude q11EdgeS002G006082E0AtanPositive q11EdgeS002G006082E0AtanValue
    q11EdgeS002G006082E0AtanMagnitude_exact q11EdgeS002G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0AtanArgument = N3.frac (3007171165693690058969) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (3007171165693690058969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007171165693690058969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082E0AtanPositive.lo = N3.frac (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba36b128e9b2d2c5
  have hBridge10 : q11EdgeS002G006082E0AtanPositive.hi = N3.frac (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df6bf8d1dee66f64
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1657661904705 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1102202547332506842672836088312621373103350507044199683287899321431933792280919587615372241170065401822098305513286254983179952338079029432524378925709442032894738432 rfl
  have hInt13 : (7361192120321664591722578085666876771580504219117075860401927480869713215669751427077347012576055133809068925809033249787640509389623184609312185219056464348728431507 : Int) * 1099511627776 < ((1657661904705 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3780407294646099756722443328910752801981566275467731757352750860732124192966870077604044023152677509320068503943788791139231647122807804304345099474290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G006082E0AtanPositive.lo) = N3.frac (1657661904705) 1099511627776 := root129_rdn_cert (1657661904705 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1657661904707 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1102416540055693153181803396730469704143925555258954167383509537912705274813447337259382227120027606508582224488173414982581826565650427000437367158469607343075098623 rfl
  have hInt17 : (7361192120326105494129929938656239665153521084625369756957775927752392579657673714881541940001600368691837112167466854705114915315265728519754929592873998187822935149 : Int) * 1099511627776 ≤ (1657661904707 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3780193301922913446213476020492904470940991227252977273257140644251352710434342327960034037202715304633584584968901631139829772895236406736432111241530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G006082E0AtanPositive.hi) = N3.frac (1657661904707) 1099511627776 := root129_rup_cert (1657661904707 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082E0AtanValue.lo = N3.frac (1657661904705) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082E0AtanValue.hi = N3.frac (1657661904707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657661904705 : Int) * 1099511627776 = (1657661904705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082E0AtanPositive.lo) = q11EdgeS002G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657661904707 : Int) * 1099511627776 = (1657661904707 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082E0AtanPositive.hi) = q11EdgeS002G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082E0 : EV := ⟨⟨((-76901357725 : Rat) / 1099511627776), ((-9612669677 : Rat) / 137438953472)⟩, ⟨((240641162001 : Rat) / 274877906944), ((1925129296265 : Rat) / 2199023255552)⟩, ⟨((1657661904705 : Rat) / 1099511627776), ((1657661904707 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082E0AtU_exact : edge q11EdgeS002G006082E0U q11EdgeS002G006082Y = q11EdgeS002G006082E0 := by
  refine q11Edge082_exact q11EdgeS002G006082E0U q11EdgeS002G006082Y q11EdgeS002G006082E0LogArgument q11EdgeS002G006082E0AtanArgument q11EdgeS002G006082E0LogValue q11EdgeS002G006082E0AtanValue q11EdgeS002G006082E0
    q11EdgeS002G006082E0LogArgument_exact q11EdgeS002G006082E0AtanArgument_exact q11EdgeS002G006082E0LogValue_exact q11EdgeS002G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E0U = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (3007171165693690058969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007171165693690058969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082E0LogValue.lo = N3.frac (240641162001) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G006082E0LogValue.hi = N3.frac (1925129296265) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240641162001 : Int) * (274877906944 : Int) = (240641162001 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) = N3.frac (240641162001) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1925129296265 : Int) * (2199023255552 : Int) = (1925129296265 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) = N3.frac (1925129296265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082E0AtanValue.lo = N3.frac (1657661904705) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082E0AtanValue.hi = N3.frac (1657661904707) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240641162001 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34236744943 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-34236744943) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345114216165498393893084856320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007171165693690058969 : Int) * (-34236744943 : Int) * (345114216165498393893084856320000 : Int) = (-102955752199798858213416282543767 : Int) * 1255518204436151405000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-102955752199798858213416282543767) (345114216165498393893084856320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1657661904705 : Int) * (4313927702068729923663560704 : Int) = (985224856969322850976171875 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.lo) = N3.frac (985224856969322850976171875) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345114216165498393893084856320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345114216165498393893084856320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-102955752199798858213416282543767 : Int) * 4313927702068729923663560704 + (985224856969322850976171875 : Int) * 345114216165498393893084856320000) * (345114216165498393893084856320000 : Int) = (-24137763642253030135322532543767 : Int) * 345114216165498393893084856320000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.lo)) = N3.frac (-24137763642253030135322532543767) (345114216165498393893084856320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1925129296265 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273893959287 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-273893959287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007171165693690058969 : Int) * (-273893959287 : Int) * (2760913729323987151144678850560000 : Int) = (-823646016825547876124051915195103 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-823646016825547876124051915195103) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1657661904707 : Int) * (4313927702068729923663560704 : Int) = (985224856970511543138515625 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.hi) = N3.frac (985224856970511543138515625) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (162406689960234538302628167680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-823646016825547876124051915195103 : Int) * 4313927702068729923663560704 + (985224856970511543138515625 : Int) * 2760913729323987151144678850560000) * (162406689960234538302628167680000 : Int) = (-11358947550848264030317759717359 : Int) * 2760913729323987151144678850560000 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.hi)) = N3.frac (-11358947550848264030317759717359) (162406689960234538302628167680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345114216165498393893084856320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-76901357725 : Int) * 345114216165498393893084856320000 ≤ (-24137763642253030135322532543767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159990095528214627676558939127808 rfl
  have hInt80 : (-24137763642253030135322532543767 : Int) * 1099511627776 < ((-76901357725 : Int)+1) * 345114216165498393893084856320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185124120637283766216525917192191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.lo))) = N3.frac (-76901357725) 1099511627776 := root129_rdn_cert (-76901357725 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (162406689960234538302628167680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-76901357416 : Int)-1) * 162406689960234538302628167680000 < (-11358947550848264030317759717359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88518433599875031856451908796415 rfl
  have hInt84 : (-11358947550848264030317759717359 : Int) * 1099511627776 ≤ (-76901357416 : Int) * 162406689960234538302628167680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73888256360359506446176258883584 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.hi))) = N3.frac (-76901357416) 1099511627776 := root129_rup_cert (-76901357416 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082E0.g.lo = N3.frac (-76901357725) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-76901357725 : Int) * 1099511627776 = (-76901357725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.lo))) = q11EdgeS002G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082E0.g.hi = N3.frac (-9612669677) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-76901357416 : Int) * 137438953472 = (-9612669677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E0AtanValue.hi))) = q11EdgeS002G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082E0.l.lo = N3.frac (240641162001) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240641162001 : Int) * 274877906944 = (240641162001 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.lo) = q11EdgeS002G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082E0.l.hi = N3.frac (1925129296265) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1925129296265 : Int) * 2199023255552 = (1925129296265 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E0LogValue.hi) = q11EdgeS002G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082E0.a.lo = N3.frac (1657661904705) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657661904705 : Int) * 1099511627776 = (1657661904705 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082E0AtanValue.lo = q11EdgeS002G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082E0.a.hi = N3.frac (1657661904707) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657661904707 : Int) * 1099511627776 = (1657661904707 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082E0AtanValue.hi = q11EdgeS002G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082E0_exact : edge (q11EdgeS002G006082X) q11EdgeS002G006082Y = q11EdgeS002G006082E0 := by
  rw [q11EdgeS002G006082E0U_exact]
  exact q11EdgeS002G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
