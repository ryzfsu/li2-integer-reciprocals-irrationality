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
def q11EdgeS002G006082F04U : Rat := ((8657003085656371381469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082F04LogArgument : Rat := ((74979874944918462352697138054141523516597961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082F04AtanArgument : Rat := ((8657003085656371381469 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082F04U_exact : q11EdgeS002G006082X + frequencyEdge 4 = q11EdgeS002G006082F04U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 2 + (9 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (8657003085656371381469 : Int) * 1255518204436151405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G006082X + frequencyEdge 4) = N3.frac (8657003085656371381469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082F04U = N3.frac (8657003085656371381469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8657003085656371381469 : Int) * 1255518204436151405000 = (8657003085656371381469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X + frequencyEdge 4) = q11EdgeS002G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082F04LogArgument_exact : q11EdgeS002G006082F04U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082F04LogArgument := by
  have hBridge1 : q11EdgeS002G006082F04U = N3.frac (8657003085656371381469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8657003085656371381469 : Int) * (8657003085656371381469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (74943702425063935373996513054141523516597961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082F04U * q11EdgeS002G006082F04U) = N3.frac (74943702425063935373996513054141523516597961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04U ^ 2) = (q11EdgeS002G006082F04U * q11EdgeS002G006082F04U) := pow_two q11EdgeS002G006082F04U
  have hBridge8 : (q11EdgeS002G006082F04U ^ 2) = N3.frac (74943702425063935373996513054141523516597961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74943702425063935373996513054141523516597961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082F04U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082F04LogArgument = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 = (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082F04U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082F04AtanArgument_exact : q11EdgeS002G006082F04U / q11EdgeS002G006082Y = q11EdgeS002G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G006082F04U = N3.frac (8657003085656371381469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8657003085656371381469 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (8657003085656371381469 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082F04U / q11EdgeS002G006082Y) = N3.frac (8657003085656371381469) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082F04AtanArgument = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8657003085656371381469 : Int) * 190190745975000000000 = (8657003085656371381469 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082F04U / q11EdgeS002G006082Y) = q11EdgeS002G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082F04LogK : Int := 6
def q11EdgeS002G006082F04LogDown : Rat := ((817181518485 : Rat) / 1099511627776)
def q11EdgeS002G006082F04LogUp : Rat := ((408590759243 : Rat) / 549755813888)
def q11EdgeS002G006082F04LogY : Rat := ((-282330109291 : Rat) / 1916693146261)
theorem q11EdgeS002G006082F04LogK_exact : logRed q11EdgeS002G006082F04LogArgument = q11EdgeS002G006082F04LogK := by
  have hBridge1 : q11EdgeS002G006082F04LogArgument = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (665600903136704415218164363229993197187641 : Int) * 74979874944918462352697138054141523516597961 + (-31660122140933459327430809498188944101697411 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082F04LogArgument.num = (74979874944918462352697138054141523516597961 : Int) ∧ q11EdgeS002G006082F04LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (665600903136704415218164363229993197187641) (-31660122140933459327430809498188944101697411) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74979874944918462352697138054141523516597961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74979874944918462352697138054141523516597961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74979874944918462352697138054141523516597961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74979874944918462352697138054141523516597961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082F04LogArgument / pow2z (5 : Int)) = N3.frac (74979874944918462352697138054141523516597961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50442430773458485553458601218671168800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50442430773458485553458601218671168799999999 rfl
  have hInt41 : (4 : Int) * 50442430773458485553458601218671168800000000 < (74979874944918462352697138054141523516597961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23169901740921444844257009287739895349793882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74979874944918462352697138054141523516597961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G006082F04LogDown_exact : rdn (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK) = q11EdgeS002G006082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogArgument = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100884861546916971106917202437342337600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74979874944918462352697138054141523516597961 : Int) * 1 * (100884861546916971106917202437342337600000000 : Int) = (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK) = N3.frac (74979874944918462352697138054141523516597961) (100884861546916971106917202437342337600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100884861546916971106917202437342337600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817181518485 : Int) * 100884861546916971106917202437342337600000000 ≤ (74979874944918462352697138054141523516597961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69620361641534110930185232259697316872564736 rfl
  have hInt18 : (74979874944918462352697138054141523516597961 : Int) * 1099511627776 < ((817181518485 : Int)+1) * 100884861546916971106917202437342337600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31264499905382860176731970177645020727435263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK)) = N3.frac (817181518485) 1099511627776 := root129_rdn_cert (817181518485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F04LogDown = N3.frac (817181518485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817181518485 : Int) * 1099511627776 = (817181518485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK)) = q11EdgeS002G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F04LogUp_exact : rup (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK) = q11EdgeS002G006082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogArgument = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100884861546916971106917202437342337600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74979874944918462352697138054141523516597961 : Int) * 1 * (100884861546916971106917202437342337600000000 : Int) = (74979874944918462352697138054141523516597961 : Int) * 1576325961670577673545581288083474025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK) = N3.frac (74979874944918462352697138054141523516597961) (100884861546916971106917202437342337600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100884861546916971106917202437342337600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817181518486 : Int)-1) * 100884861546916971106917202437342337600000000 < (74979874944918462352697138054141523516597961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69620361641534110930185232259697316872564735 rfl
  have hInt18 : (74979874944918462352697138054141523516597961 : Int) * 1099511627776 ≤ (817181518486 : Int) * 100884861546916971106917202437342337600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31264499905382860176731970177645020727435264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK)) = N3.frac (817181518486) 1099511627776 := root129_rup_cert (817181518486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F04LogUp = N3.frac (408590759243) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817181518486 : Int) * 549755813888 = (408590759243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082F04LogArgument / pow2z q11EdgeS002G006082F04LogK)) = q11EdgeS002G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F04LogY_exact : logCoordinate q11EdgeS002G006082F04LogDown = q11EdgeS002G006082F04LogY := by
  have hBridge1 : q11EdgeS002G006082F04LogDown = N3.frac (817181518485) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817181518485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282330109291 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082F04LogDown - (1 : Rat)) = N3.frac (-282330109291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817181518485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916693146261 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082F04LogDown + (1 : Rat)) = N3.frac (1916693146261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282330109291 : Int) * 1099511627776 * (1916693146261 : Int) = (-282330109291 : Int) * 1099511627776 * (1916693146261 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082F04LogDown - (1 : Rat)) / (q11EdgeS002G006082F04LogDown + (1 : Rat))) = N3.frac (-282330109291) (1916693146261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082F04LogDown = ((q11EdgeS002G006082F04LogDown - (1 : Rat)) / (q11EdgeS002G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082F04LogDown = N3.frac (-282330109291) (1916693146261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt23 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282330109291 : Int) * 1916693146261 = (-282330109291 : Int) * 1916693146261 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082F04LogDown = q11EdgeS002G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082F04LogH0 : Rat := ((2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868 : Rat) / 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465)
def q11EdgeS002G006082F04LogH1 : Rat := ((213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563 : Rat) / 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665)
def q11EdgeS002G006082F04LogH2 : Rat := ((34901312174699856148271694411989604667614346722561025139203834009652764636768 : Rat) / 171798266891912804902965397519538347888189490193681461541924074035754143058865)
def q11EdgeS002G006082F04LogH3 : Rat := ((1359068677724604517384151237267301686753905495817279 : Rat) / 9352841923479828670886776909680287496468607595826213)
def q11EdgeS002G006082F04LogH4 : Rat := ((41128231401673214561785460 : Rat) / 363697549075465222689731979)
def q11EdgeS002G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F04LogP1 : Rat := ((79710290612268004522681 : Rat) / 3673712616923891138280121)
def q11EdgeS002G006082F04LogP2 : Rat := ((6353730429492220771320537537165721470643427761 : Rat) / 13496164391745784517874136954805609663013863774641)
def q11EdgeS002G006082F04LogP3 : Rat := ((506457699006835321766222649844554843546336095937473264943036509547241 : Rat) / 49581029406035441530437344161482928683460170330066799867799155565874211561)
def q11EdgeS002G006082F04LogP4 : Rat := ((40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121 : Rat) / 182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881)
def q11EdgeS002G006082F04LogP5 : Rat := ((3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401 : Rat) / 669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601)
def q11EdgeS002G006082F04LogP6 : Rat := ((256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081 : Rat) / 2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721)
theorem q11EdgeS002G006082F04LogH6_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 6 0 = q11EdgeS002G006082F04LogH6 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082F04LogH5_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 5 1 = q11EdgeS002G006082F04LogH5 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3673712616923891138280121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH6)) = q11EdgeS002G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 5 0 q11EdgeS002G006082F04LogH6 q11EdgeS002G006082F04LogH5 q11EdgeS002G006082F04LogH6_exact hBridge32
theorem q11EdgeS002G006082F04LogH4_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 4 2 = q11EdgeS002G006082F04LogH4 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH4 = N3.frac (41128231401673214561785460) (363697549075465222689731979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40410838786162802521081331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (1 : Int) * (40410838786162802521081331 : Int) = (79710290612268004522681 : Int) * 3673712616923891138280121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH5) = N3.frac (79710290612268004522681) (40410838786162802521081331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40410838786162802521081331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363697549075465222689731979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40410838786162802521081331 + (79710290612268004522681 : Int) * 9) * (363697549075465222689731979 : Int) = (41128231401673214561785460 : Int) * 9 * 40410838786162802521081331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH5)) = N3.frac (41128231401673214561785460) (363697549075465222689731979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363697549075465222689731979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363697549075465222689731979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41128231401673214561785460 : Int) * 363697549075465222689731979 = (41128231401673214561785460 : Int) * 363697549075465222689731979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH5)) = q11EdgeS002G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 4 1 q11EdgeS002G006082F04LogH5 q11EdgeS002G006082F04LogH4 q11EdgeS002G006082F04LogH5_exact hBridge32
theorem q11EdgeS002G006082F04LogH3_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 3 3 = q11EdgeS002G006082F04LogH3 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH3 = N3.frac (1359068677724604517384151237267301686753905495817279) (9352841923479828670886776909680287496468607595826213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH4 = N3.frac (41128231401673214561785460) (363697549075465222689731979) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363697549075465222689731979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1336120274782832667269539558525755356638372513689459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (41128231401673214561785460 : Int) * (1336120274782832667269539558525755356638372513689459 : Int) = (3278343277395978587801668391649475730790426018260 : Int) * 3673712616923891138280121 * 363697549075465222689731979 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH4) = N3.frac (3278343277395978587801668391649475730790426018260) (1336120274782832667269539558525755356638372513689459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1336120274782832667269539558525755356638372513689459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9352841923479828670886776909680287496468607595826213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1336120274782832667269539558525755356638372513689459 + (3278343277395978587801668391649475730790426018260 : Int) * 7) * (9352841923479828670886776909680287496468607595826213 : Int) = (1359068677724604517384151237267301686753905495817279 : Int) * 7 * 1336120274782832667269539558525755356638372513689459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH4)) = N3.frac (1359068677724604517384151237267301686753905495817279) (9352841923479828670886776909680287496468607595826213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9352841923479828670886776909680287496468607595826213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9352841923479828670886776909680287496468607595826213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1359068677724604517384151237267301686753905495817279 : Int) * 9352841923479828670886776909680287496468607595826213 = (1359068677724604517384151237267301686753905495817279 : Int) * 9352841923479828670886776909680287496468607595826213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH4)) = q11EdgeS002G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 3 2 q11EdgeS002G006082F04LogH4 q11EdgeS002G006082F04LogH3 q11EdgeS002G006082F04LogH4_exact hBridge32
theorem q11EdgeS002G006082F04LogH2_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 2 4 = q11EdgeS002G006082F04LogH2 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH2 = N3.frac (34901312174699856148271694411989604667614346722561025139203834009652764636768) (171798266891912804902965397519538347888189490193681461541924074035754143058865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH3 = N3.frac (1359068677724604517384151237267301686753905495817279) (9352841923479828670886776909680287496468607595826213) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9352841923479828670886776909680287496468607595826213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34359653378382560980593079503907669577637898038736292308384814807150828611773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (1359068677724604517384151237267301686753905495817279 : Int) * (34359653378382560980593079503907669577637898038736292308384814807150828611773 : Int) = (108331759263459033535722981616387017995289736764946566163803840500387204999 : Int) * 3673712616923891138280121 * 9352841923479828670886776909680287496468607595826213 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH3) = N3.frac (108331759263459033535722981616387017995289736764946566163803840500387204999) (34359653378382560980593079503907669577637898038736292308384814807150828611773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34359653378382560980593079503907669577637898038736292308384814807150828611773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171798266891912804902965397519538347888189490193681461541924074035754143058865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34359653378382560980593079503907669577637898038736292308384814807150828611773 + (108331759263459033535722981616387017995289736764946566163803840500387204999 : Int) * 5) * (171798266891912804902965397519538347888189490193681461541924074035754143058865 : Int) = (34901312174699856148271694411989604667614346722561025139203834009652764636768 : Int) * 5 * 34359653378382560980593079503907669577637898038736292308384814807150828611773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH3)) = N3.frac (34901312174699856148271694411989604667614346722561025139203834009652764636768) (171798266891912804902965397519538347888189490193681461541924074035754143058865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171798266891912804902965397519538347888189490193681461541924074035754143058865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171798266891912804902965397519538347888189490193681461541924074035754143058865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34901312174699856148271694411989604667614346722561025139203834009652764636768 : Int) * 171798266891912804902965397519538347888189490193681461541924074035754143058865 = (34901312174699856148271694411989604667614346722561025139203834009652764636768 : Int) * 171798266891912804902965397519538347888189490193681461541924074035754143058865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH3)) = q11EdgeS002G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 2 3 q11EdgeS002G006082F04LogH3 q11EdgeS002G006082F04LogH2 q11EdgeS002G006082F04LogH3_exact hBridge32
theorem q11EdgeS002G006082F04LogH1_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 1 5 = q11EdgeS002G006082F04LogH1 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH1 = N3.frac (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563) (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH2 = N3.frac (34901312174699856148271694411989604667614346722561025139203834009652764636768) (171798266891912804902965397519538347888189490193681461541924074035754143058865) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171798266891912804902965397519538347888189490193681461541924074035754143058865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (34901312174699856148271694411989604667614346722561025139203834009652764636768 : Int) * (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) = (2781993736194812956963652732144804763802519610958346923402942967490357447520136043955045044182535008 : Int) * 3673712616923891138280121 * 171798266891912804902965397519538347888189490193681461541924074035754143058865 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH2) = N3.frac (2781993736194812956963652732144804763802519610958346923402942967490357447520136043955045044182535008) (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 + (2781993736194812956963652732144804763802519610958346923402942967490357447520136043955045044182535008 : Int) * 3) * (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) = (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563 : Int) * 3 * 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH2)) = N3.frac (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563) (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563 : Int) * 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 = (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563 : Int) * 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH2)) = q11EdgeS002G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 1 4 q11EdgeS002G006082F04LogH2 q11EdgeS002G006082F04LogH1 q11EdgeS002G006082F04LogH2_exact hBridge32
theorem q11EdgeS002G006082F04LogH0_exact : hsum (q11EdgeS002G006082F04LogY ^ 2) 0 6 = q11EdgeS002G006082F04LogH0 := by
  have hBridge1 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt2 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge6 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge8 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F04LogH0 = N3.frac (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868) (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F04LogH1 = N3.frac (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563) (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665) := rfl
  have hInt19 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79710290612268004522681 : Int) * (213161147285020838322727647171339912311739492646546931975187282232584938310418683578181402426236642563 : Int) * (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) = (16991136997333473968712743749390325263517468831116005084038728359832684652807891093827985199750679552083173245257248823471403 : Int) * 3673712616923891138280121 * 631137460646478076097291983317585322643810919106765755155353017795283742588695642602679072146162322665 := rfl
  have hBridge23 : ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH1) = N3.frac (16991136997333473968712743749390325263517468831116005084038728359832684652807891093827985199750679552083173245257248823471403) (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 + (16991136997333473968712743749390325263517468831116005084038728359832684652807891093827985199750679552083173245257248823471403 : Int) * 1) * (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) = (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868 : Int) * 1 * 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH1)) = N3.frac (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868) (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868 : Int) * 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 = (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868 : Int) * 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F04LogY ^ 2) * q11EdgeS002G006082F04LogH1)) = q11EdgeS002G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 0 5 q11EdgeS002G006082F04LogH1 q11EdgeS002G006082F04LogH0 q11EdgeS002G006082F04LogH1_exact hBridge32
theorem q11EdgeS002G006082F04LogP0_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F04LogP0 := by
  have hBridge1 : q11EdgeS002G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082F04LogP1_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F04LogP1 := by
  have hBridge1 : q11EdgeS002G006082F04LogP1 = N3.frac (79710290612268004522681) (3673712616923891138280121) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79710290612268004522681 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP0 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79710290612268004522681 : Int) * 3673712616923891138280121 = (79710290612268004522681 : Int) * 3673712616923891138280121 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP0 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 0 q11EdgeS002G006082F04LogP0 q11EdgeS002G006082F04LogP1 q11EdgeS002G006082F04LogP0_exact hBridge19
theorem q11EdgeS002G006082F04LogP2_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F04LogP2 := by
  have hBridge1 : q11EdgeS002G006082F04LogP2 = N3.frac (6353730429492220771320537537165721470643427761) (13496164391745784517874136954805609663013863774641) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP1 = N3.frac (79710290612268004522681) (3673712616923891138280121) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13496164391745784517874136954805609663013863774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79710290612268004522681 : Int) * (79710290612268004522681 : Int) * (13496164391745784517874136954805609663013863774641 : Int) = (6353730429492220771320537537165721470643427761 : Int) * 3673712616923891138280121 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP1 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (6353730429492220771320537537165721470643427761) (13496164391745784517874136954805609663013863774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13496164391745784517874136954805609663013863774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13496164391745784517874136954805609663013863774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6353730429492220771320537537165721470643427761 : Int) * 13496164391745784517874136954805609663013863774641 = (6353730429492220771320537537165721470643427761 : Int) * 13496164391745784517874136954805609663013863774641 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP1 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 1 q11EdgeS002G006082F04LogP1 q11EdgeS002G006082F04LogP2 q11EdgeS002G006082F04LogP1_exact hBridge19
theorem q11EdgeS002G006082F04LogP3_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F04LogP3 := by
  have hBridge1 : q11EdgeS002G006082F04LogP3 = N3.frac (506457699006835321766222649844554843546336095937473264943036509547241) (49581029406035441530437344161482928683460170330066799867799155565874211561) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP2 = N3.frac (6353730429492220771320537537165721470643427761) (13496164391745784517874136954805609663013863774641) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (13496164391745784517874136954805609663013863774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49581029406035441530437344161482928683460170330066799867799155565874211561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6353730429492220771320537537165721470643427761 : Int) * (79710290612268004522681 : Int) * (49581029406035441530437344161482928683460170330066799867799155565874211561 : Int) = (506457699006835321766222649844554843546336095937473264943036509547241 : Int) * 13496164391745784517874136954805609663013863774641 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP2 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (506457699006835321766222649844554843546336095937473264943036509547241) (49581029406035441530437344161482928683460170330066799867799155565874211561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49581029406035441530437344161482928683460170330066799867799155565874211561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49581029406035441530437344161482928683460170330066799867799155565874211561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506457699006835321766222649844554843546336095937473264943036509547241 : Int) * 49581029406035441530437344161482928683460170330066799867799155565874211561 = (506457699006835321766222649844554843546336095937473264943036509547241 : Int) * 49581029406035441530437344161482928683460170330066799867799155565874211561 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP2 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 2 q11EdgeS002G006082F04LogP2 q11EdgeS002G006082F04LogP3 q11EdgeS002G006082F04LogP2_exact hBridge19
theorem q11EdgeS002G006082F04LogP4_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F04LogP4 := by
  have hBridge1 : q11EdgeS002G006082F04LogP4 = N3.frac (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121) (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP3 = N3.frac (506457699006835321766222649844554843546336095937473264943036509547241) (49581029406035441530437344161482928683460170330066799867799155565874211561) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (49581029406035441530437344161482928683460170330066799867799155565874211561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (506457699006835321766222649844554843546336095937473264943036509547241 : Int) * (79710290612268004522681 : Int) * (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 : Int) = (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121 : Int) * 49581029406035441530437344161482928683460170330066799867799155565874211561 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP3 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121) (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121 : Int) * 182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 = (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121 : Int) * 182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP3 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 3 q11EdgeS002G006082F04LogP3 q11EdgeS002G006082F04LogP4 q11EdgeS002G006082F04LogP3_exact hBridge19
theorem q11EdgeS002G006082F04LogP5_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F04LogP5 := by
  have hBridge1 : q11EdgeS002G006082F04LogP5 = N3.frac (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401) (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP4 = N3.frac (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121) (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40369890370655400226292581012772510755990603814693068968288035347328949803197456623625473121 : Int) * (79710290612268004522681 : Int) * (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 : Int) = (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401 : Int) * 182146453289026861788540254925710049825053656307868904806739687675406563517661080116213296434678881 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP4 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401) (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401 : Int) * 669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 = (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401 : Int) * 669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP4 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 4 q11EdgeS002G006082F04LogP4 q11EdgeS002G006082F04LogP5 q11EdgeS002G006082F04LogP4_exact hBridge19
theorem q11EdgeS002G006082F04LogP6_exact : (q11EdgeS002G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F04LogP6 := by
  have hBridge1 : q11EdgeS002G006082F04LogP6 = N3.frac (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081) (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721) := rfl
  have hBridge2 : q11EdgeS002G006082F04LogP5 = N3.frac (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401) (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601) := rfl
  have hBridge3 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hInt4 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge8 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge10 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge9.trans hBridge8
  have hInt11 : (669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3217895693430341662144423994574432678765486470320137523281076103381483994812613625528749710770912586843506400357401 : Int) * (79710290612268004522681 : Int) * (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 : Int) = (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081 : Int) * 669153723575836170578334575636595817833480258196096323967004368516369750923601521467443273645035839155463294842235260824601 * 3673712616923891138280121 := rfl
  have hBridge15 : (q11EdgeS002G006082F04LogP5 * (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081) (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081 : Int) * 2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 = (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081 : Int) * 2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 := rfl
  have hBridge19 : (q11EdgeS002G006082F04LogP5 * (q11EdgeS002G006082F04LogY ^ 2)) = q11EdgeS002G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04LogY ^ 2) 5 q11EdgeS002G006082F04LogP5 q11EdgeS002G006082F04LogP6 q11EdgeS002G006082F04LogP5_exact hBridge19
def q11EdgeS002G006082F04LogPositive : QI := ⟨((1061612271457 : Rat) / 274877906944), ((1061612271475 : Rat) / 274877906944)⟩
theorem q11EdgeS002G006082F04LogPositive_exact : logPos q11EdgeS002G006082F04LogArgument q11EdgeS002G006082F04LogK = q11EdgeS002G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082F04LogArgument q11EdgeS002G006082F04LogK q11EdgeS002G006082F04LogDown q11EdgeS002G006082F04LogUp q11EdgeS002G006082F04LogY q11EdgeS002G006082F04LogH0 q11EdgeS002G006082F04LogP6 q11EdgeS002G006082F04LogPositive
    q11EdgeS002G006082F04LogDown_exact q11EdgeS002G006082F04LogUp_exact q11EdgeS002G006082F04LogY_exact q11EdgeS002G006082F04LogH0_exact q11EdgeS002G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04LogDown = N3.frac (817181518485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F04LogUp = N3.frac (408590759243) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082F04LogY = N3.frac (-282330109291) (1916693146261) := rfl
  have hBridge7 : q11EdgeS002G006082F04LogH0 = N3.frac (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868) (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465) := rfl
  have hBridge8 : q11EdgeS002G006082F04LogP6 = N3.frac (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081) (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817181518485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817181518484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916693146261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916693146260 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282330109291 : Int) * 1 < (0 : Int) * 1916693146261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282330109290 rfl
  have hBridge16 : q11EdgeS002G006082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082F04LogY) = N3.frac (282330109291) (1916693146261) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282330109291) (1916693146261))
  have hInt18 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282330109291 : Int) * (2335608789187605805022642048330194834056526563480589767629708865269053871603087162978518928379799862225763489873602427580713868 : Int) * (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) = (-659412684712356926034668566234636011554502753539319558452031997949923573689866280096724378134781096658906548611931745154745859076239347588 : Int) * 1916693146261 * 2318617652190272331053929304580804508793009094649473762545670136909221186950279271884690943180049182673680316628345178757242465 := rfl
  have hBridge22 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0) = N3.frac (-659412684712356926034668566234636011554502753539319558452031997949923573689866280096724378134781096658906548611931745154745859076239347588) (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-659412684712356926034668566234636011554502753539319558452031997949923573689866280096724378134781096658906548611931745154745859076239347588 : Int) * (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) = (-1318825369424713852069337132469272023109005507078639116904063995899847147379732560193448756269562193317813097223863490309491718152478695176 : Int) * 1 * 4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) = N3.frac (-1318825369424713852069337132469272023109005507078639116904063995899847147379732560193448756269562193317813097223863490309491718152478695176) (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4711765508394284727535046526155513510580195873784322779391607791939431240599740989955159666471656672703087562315422907757969844294534484477985501952571695070181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282330109291 : Int) * (256499400883298203667338199947559704608978172108571187062355403890815867452426922602250777201308298296222458169946223268291565742810712081 : Int) * (4711765508394284727535046526155513510580195873784322779391607791939431240599740989955159666471656672703087562315422907757969844294534484477985501952571695070181 : Int) = (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 1916693146261 * 2458278476962151167961616465924134740435909455968050094641464699659341795334334013094497959379666245910911538331694434020477056067685219783386056721 := rfl
  have hBridge32 : ((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) = N3.frac (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571) (4711765508394284727535046526155513510580195873784322779391607791939431240599740989955159666471656672703087562315422907757969844294534484477985501952571695070181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916693146261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282330109291 : Int) * (-282330109291 : Int) * (3673712616923891138280121 : Int) = (79710290612268004522681 : Int) * 1916693146261 * 1916693146261 := rfl
  have hBridge37 : (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) = N3.frac (79710290612268004522681) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082F04LogY ^ 2) = (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogY) := pow_two q11EdgeS002G006082F04LogY
  have hBridge39 : (q11EdgeS002G006082F04LogY ^ 2) = N3.frac (79710290612268004522681) (3673712616923891138280121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3673712616923891138280121 - (79710290612268004522681 : Int) * 1) * (3673712616923891138280121 : Int) = (3594002326311623133757440 : Int) * 1 * 3673712616923891138280121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2)) = N3.frac (3594002326311623133757440) (3673712616923891138280121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4711765508394284727535046526155513510580195873784322779391607791939431240599740989955159666471656672703087562315422907757969844294534484477985501952571695070181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3673712616923891138280121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4609532090287277147018137894906170825118642980422572717909910741638160332626885539557736173526867350554655004462161358920911487821753119310592040623792812195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3594002326311623133757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 3673712616923891138280121 * (4609532090287277147018137894906170825118642980422572717909910741638160332626885539557736173526867350554655004462161358920911487821753119310592040623792812195840 : Int) = (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 4711765508394284727535046526155513510580195873784322779391607791939431240599740989955159666471656672703087562315422907757969844294534484477985501952571695070181 * (3594002326311623133757440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))) = N3.frac (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571) (4609532090287277147018137894906170825118642980422572717909910741638160332626885539557736173526867350554655004462161358920911487821753119310592040623792812195840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4609532090287277147018137894906170825118642980422572717909910741638160332626885539557736173526867350554655004462161358920911487821753119310592040623792812195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * (2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 : Int) = (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 1 * 4609532090287277147018137894906170825118642980422572717909910741638160332626885539557736173526867350554655004462161358920911487821753119310592040623792812195840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2)))) = N3.frac (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571) (2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G006082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G006082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408590759243 : Int) * 1099511627776 - (817181518485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817181518485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817181518485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817181518485 : Int) = (1 : Int) * 1099511627776 * (817181518485 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) / q11EdgeS002G006082F04LogDown) = N3.frac (1) (817181518485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1318825369424713852069337132469272023109005507078639116904063995899847147379732560193448756269562193317813097223863490309491718152478695176 : Int) * 2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 - (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365) * (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) = (-157995381540435355421328386252709445072103308894715796709257106224381475423587677367464321920993258194261303472672275550140909014912267257513870015321187303699549 : Int) * 4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 * 2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) = N3.frac (-157995381540435355421328386252709445072103308894715796709257106224381475423587677367464321920993258194261303472672275550140909014912267257513870015321187303699549) (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-157995381540435355421328386252709445072103308894715796709257106224381475423587677367464321920993258194261303472672275550140909014912267257513870015321187303699549 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520) * (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Int) = (196094317408870154808872809398881112176794012454076198074434502603274853245869304948705809927780123403310844588455839096931878024752669696601376895724678484289374459101871356979 : Int) * 532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogK : Rat) * L2.lo)) = N3.frac (196094317408870154808872809398881112176794012454076198074434502603274853245869304948705809927780123403310844588455839096931878024752669696601376895724678484289374459101871356979) (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1318825369424713852069337132469272023109005507078639116904063995899847147379732560193448756269562193317813097223863490309491718152478695176 : Int) * 2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 + (72417503884457603777943570998253741871000483751246311161168406412378490489000662801484260049835062966157715707569593066929444971021259939354264044571 : Int) * 4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365) * (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) = (-157995381506978468626708973307299515270910080150313573216181310467921671661068814761546015706707530051237504382307410893243757017990863680902047923339517315107747 : Int) * 4444078562752866072026170332863649953665047241225287006881630115415205778958891653001280523083380048543537854154489596086149522181285173365 * 2304766045143638573509068947453085412559321490211286358954955370819080166313442769778868086763433675277327502231080679460455743910876559655296020311896406097920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) = N3.frac (-157995381506978468626708973307299515270910080150313573216181310467921671661068814761546015706707530051237504382307410893243757017990863680902047923339517315107747) (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817181518485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157995381506978468626708973307299515270910080150313573216181310467921671661068814761546015706707530051237504382307410893243757017990863680902047923339517315107747 : Int) * 817181518485 + (1 : Int) * 532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520) * (106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904 : Int) = (-31599076301265391963888545852434227912817793323182316694722247334926488891095029201479200661022032482147559224734918253208024018532275695650765065224431316104583 : Int) * 532400956428180510480594926861662730301203264238807148918594690659207518418405279818918528042353178989062653015379636955365276843412485280373380692048069808619520 * 817181518485 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) / q11EdgeS002G006082F04LogDown)) = N3.frac (-31599076301265391963888545852434227912817793323182316694722247334926488891095029201479200661022032482147559224734918253208024018532275695650765065224431316104583) (106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-31599076301265391963888545852434227912817793323182316694722247334926488891095029201479200661022032482147559224734918253208024018532275695650765065224431316104583 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904) * (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Int) = (196094317412122984895111676465179347933753728472750494417041341700792045501044332748695850108596156524652265574369287750919301429479000129587849631154395131900885144464905454541 : Int) * 106480191285636102096118985372332546060240652847761429783718938131841503683681055963783705608470635797812530603075927391073055368682497056074676138409613961723904 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) / q11EdgeS002G006082F04LogDown)) + ((q11EdgeS002G006082F04LogK : Rat) * L2.hi)) = N3.frac (196094317412122984895111676465179347933753728472750494417041341700792045501044332748695850108596156524652265574369287750919301429479000129587849631154395131900885144464905454541) (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246449085828 : Int) * 50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 ≤ (196094317408870154808872809398881112176794012454076198074434502603274853245869304948705809927780123403310844588455839096931878024752669696601376895724678484289374459101871356979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45019594713793724776695165288100999091406694970762321360147682752834270792584759056227860787780563222178247813561014371652288118924161313815433355050733091898114719730267848704 rfl
  have hInt115 : (196094317408870154808872809398881112176794012454076198074434502603274853245869304948705809927780123403310844588455839096931878024752669696601376895724678484289374459101871356979 : Int) * 1099511627776 < ((4246449085828 : Int)+1) * 50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5754117103774149223910887764959792906617603147715228089638950801548770438418552083729426813914800679824339792428407182471139924766757158510214065074090460101885280269732151295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogK : Rat) * L2.lo))) = N3.frac (4246449085828) 1099511627776 := root129_rdn_cert (4246449085828 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246449085900 : Int)-1) * 50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 < (196094317412122984895111676465179347933753728472750494417041341700792045501044332748695850108596156524652265574369287750919301429479000129587849631154395131900885144464905454541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16610558665717856357316306332569647782959113789905349726543557024273519544450903915942386312645639054577223583820184791656523197072472099665604583966157037825112828316080930815 rfl
  have hInt119 : (196094317412122984895111676465179347933753728472750494417041341700792045501044332748695850108596156524652265574369287750919301429479000129587849631154395131900885144464905454541 : Int) * 1099511627776 ≤ (4246449085900 : Int) * 50773711817567874000606053053060791998024298118477549449786633554383041231003311139957287601695363902002587605989421554123428043690918472325647420124823552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34163153151850017643289746720491144215065184328572199723243076530109521686552407224014901289049724847425364022169236762466904846618446372660042836158666514174887171683919069184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) / q11EdgeS002G006082F04LogDown)) + ((q11EdgeS002G006082F04LogK : Rat) * L2.hi))) = N3.frac (4246449085900) 1099511627776 := root129_rup_cert (4246449085900 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082F04LogPositive.lo = N3.frac (1061612271457) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G006082F04LogPositive.hi = N3.frac (1061612271475) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246449085828 : Int) * 274877906944 = (1061612271457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogK : Rat) * L2.lo))) = q11EdgeS002G006082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246449085900 : Int) * 274877906944 = (1061612271475 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082F04LogY * q11EdgeS002G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F04LogY) * q11EdgeS002G006082F04LogP6) / ((1 : Rat) - (q11EdgeS002G006082F04LogY ^ 2))))) + ((q11EdgeS002G006082F04LogUp - q11EdgeS002G006082F04LogDown) / q11EdgeS002G006082F04LogDown)) + ((q11EdgeS002G006082F04LogK : Rat) * L2.hi))) = q11EdgeS002G006082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082F04LogValue : QI := ⟨((1061612271457 : Rat) / 274877906944), ((1061612271475 : Rat) / 274877906944)⟩
theorem q11EdgeS002G006082F04LogValue_exact : logI q11EdgeS002G006082F04LogArgument = q11EdgeS002G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082F04LogArgument q11EdgeS002G006082F04LogK q11EdgeS002G006082F04LogPositive q11EdgeS002G006082F04LogValue q11EdgeS002G006082F04LogK_exact q11EdgeS002G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04LogArgument = N3.frac (74979874944918462352697138054141523516597961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (74979874944918462352697138054141523516597961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74979874944918462352697138054141523516597960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F04LogPositive.lo = N3.frac (1061612271457) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G006082F04LogPositive.hi = N3.frac (1061612271475) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G006082F04LogValue.lo = N3.frac (1061612271457) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G006082F04LogValue.hi = N3.frac (1061612271475) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061612271457 : Int) * 274877906944 = (1061612271457 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G006082F04LogPositive.lo = q11EdgeS002G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061612271475 : Int) * 274877906944 = (1061612271475 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G006082F04LogPositive.hi = q11EdgeS002G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082F04AtanMagnitude : Rat := ((8657003085656371381469 : Rat) / 190190745975000000000)
def q11EdgeS002G006082F04AtanReduced : Rat := ((190190745975000000000 : Rat) / 8657003085656371381469)
def q11EdgeS002G006082F04AtanRatio : Rat := ((190190745975000000000 : Rat) / 8657003085656371381469)
def q11EdgeS002G006082F04AtanDown : Rat := ((24155811731 : Rat) / 1099511627776)
def q11EdgeS002G006082F04AtanUp : Rat := ((6038952933 : Rat) / 274877906944)
def q11EdgeS002G006082F04AtanIndex : Nat := 0
theorem q11EdgeS002G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082F04AtanArgument = q11EdgeS002G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082F04AtanArgument = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (8657003085656371381469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657003085656371381469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082F04AtanMagnitude = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8657003085656371381469 : Int) * 190190745975000000000 = (8657003085656371381469 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082F04AtanArgument = q11EdgeS002G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082F04AtanMagnitude = q11EdgeS002G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G006082F04AtanMagnitude = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (8657003085656371381469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8466812339681371381468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (8657003085656371381469 : Int) = (190190745975000000000 : Int) * 1 * (8657003085656371381469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082F04AtanMagnitude) = N3.frac (190190745975000000000) (8657003085656371381469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082F04AtanReduced = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hInt14 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 8657003085656371381469 = (190190745975000000000 : Int) * 8657003085656371381469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082F04AtanMagnitude) = q11EdgeS002G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082F04AtanIndex_exact : atIdx q11EdgeS002G006082F04AtanReduced = q11EdgeS002G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G006082F04AtanReduced = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8657003085656371381469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8657003085656371381468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 8657003085656371381469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7135477117856371381468 rfl
  have hBridge13 : q11EdgeS002G006082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082F04AtanIndex]
theorem q11EdgeS002G006082F04AtanRatio_exact : (q11EdgeS002G006082F04AtanReduced - (q11EdgeS002G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082F04AtanReduced * ((q11EdgeS002G006082F04AtanIndex : Rat) / 4)) = q11EdgeS002G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G006082F04AtanReduced = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 8657003085656371381469) * (8657003085656371381469 : Int) = (190190745975000000000 : Int) * 8657003085656371381469 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082F04AtanReduced - ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (8657003085656371381469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8657003085656371381469 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082F04AtanReduced * ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082F04AtanReduced * ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (8657003085656371381469 : Int) = (190190745975000000000 : Int) * 8657003085656371381469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F04AtanReduced - ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F04AtanReduced * ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (8657003085656371381469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082F04AtanRatio = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hInt35 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8657003085656371381469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 8657003085656371381469 = (190190745975000000000 : Int) * 8657003085656371381469 := rfl
  have hBridge38 : ((q11EdgeS002G006082F04AtanReduced - ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F04AtanReduced * ((q11EdgeS002G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082F04AtanDown_exact : rdn q11EdgeS002G006082F04AtanRatio = q11EdgeS002G006082F04AtanDown := by
  have hBridge1 : q11EdgeS002G006082F04AtanRatio = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hInt2 : 0 < (8657003085656371381469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24155811731 : Int) * 8657003085656371381469 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3102596550218453787161 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((24155811731 : Int)+1) * 8657003085656371381469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5554406535437917594307 rfl
  have hBridge5 : (rdn q11EdgeS002G006082F04AtanRatio) = N3.frac (24155811731) 1099511627776 := root129_rdn_cert (24155811731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24155811731 : Int) * 1099511627776 = (24155811731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082F04AtanRatio) = q11EdgeS002G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082F04AtanUp_exact : rup q11EdgeS002G006082F04AtanRatio = q11EdgeS002G006082F04AtanUp := by
  have hBridge1 : q11EdgeS002G006082F04AtanRatio = N3.frac (190190745975000000000) (8657003085656371381469) := rfl
  have hInt2 : 0 < (8657003085656371381469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24155811732 : Int)-1) * 8657003085656371381469 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3102596550218453787160 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (24155811732 : Int) * 8657003085656371381469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5554406535437917594308 rfl
  have hBridge5 : (rup q11EdgeS002G006082F04AtanRatio) = N3.frac (24155811732) 1099511627776 := root129_rup_cert (24155811732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F04AtanUp = N3.frac (6038952933) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24155811732 : Int) * 274877906944 = (6038952933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082F04AtanRatio) = q11EdgeS002G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082F04AtanH0 : Rat := ((8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082F04AtanH1 : Rat := ((2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082F04AtanH2 : Rat := ((1224003042782893702372527047782284404742753820751257838678253823777956596893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082F04AtanH3 : Rat := ((144634366811498486263662124399892709563753934134575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082F04AtanH4 : Rat := ((13292932486597469266820687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F04AtanP1 : Rat := ((583503240383517216361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082F04AtanP2 : Rat := ((340476031538064676831934474525290086082321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082F04AtanP3 : Rat := ((198668867675381342114105311624968785069603730930361817814053881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082F04AtanP4 : Rat := ((115923928051909212467583004331136838935389884547364855586542558204680206345988747041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082F04AtanP5 : Rat := ((67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082F04AtanP6 : Rat := ((39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082F04AtanH6_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 6 0 = q11EdgeS002G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082F04AtanH5_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 5 1 = q11EdgeS002G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-583503240383517216361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH6)) = q11EdgeS002G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 5 0 q11EdgeS002G006082F04AtanH6 q11EdgeS002G006082F04AtanH5 q11EdgeS002G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ac7422aafdcefd9 : q11EdgeS002G006082F04AtanH4 = N3.frac (13292932486597469266820687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanH4_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 4 2 = q11EdgeS002G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH4 = N3.frac (13292932486597469266820687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ac7422aafdcefd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-583503240383517216361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-583503240383517216361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH5) = N3.frac (-583503240383517216361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-583503240383517216361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292932486597469266820687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH5)) = N3.frac (13292932486597469266820687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292932486597469266820687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292932486597469266820687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH5)) = q11EdgeS002G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 4 1 q11EdgeS002G006082F04AtanH5 q11EdgeS002G006082F04AtanH4 q11EdgeS002G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14b7a5b9cd1b06b6 : q11EdgeS002G006082F04AtanH3 = N3.frac (144634366811498486263662124399892709563753934134575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanH3_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 3 3 = q11EdgeS002G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH3 = N3.frac (144634366811498486263662124399892709563753934134575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14b7a5b9cd1b06b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH4 = N3.frac (13292932486597469266820687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ac7422aafdcefd9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-583503240383517216361 : Int) * (13292932486597469266820687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7756469180128948357524862717044197454769660007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH4) = N3.frac (-7756469180128948357524862717044197454769660007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7756469180128948357524862717044197454769660007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144634366811498486263662124399892709563753934134575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH4)) = N3.frac (144634366811498486263662124399892709563753934134575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144634366811498486263662124399892709563753934134575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144634366811498486263662124399892709563753934134575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH4)) = q11EdgeS002G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 3 2 q11EdgeS002G006082F04AtanH4 q11EdgeS002G006082F04AtanH3 q11EdgeS002G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_24605fb9a0a495ea : q11EdgeS002G006082F04AtanH2 = N3.frac (1224003042782893702372527047782284404742753820751257838678253823777956596893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanH2_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 2 4 = q11EdgeS002G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH2 = N3.frac (1224003042782893702372527047782284404742753820751257838678253823777956596893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24605fb9a0a495ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH3 = N3.frac (144634366811498486263662124399892709563753934134575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14b7a5b9cd1b06b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-583503240383517216361 : Int) * (144634366811498486263662124399892709563753934134575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-84394621705327605739624046511625345138503956709219860003854743565781575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH3) = N3.frac (-84394621705327605739624046511625345138503956709219860003854743565781575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-84394621705327605739624046511625345138503956709219860003854743565781575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224003042782893702372527047782284404742753820751257838678253823777956596893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH3)) = N3.frac (1224003042782893702372527047782284404742753820751257838678253823777956596893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224003042782893702372527047782284404742753820751257838678253823777956596893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224003042782893702372527047782284404742753820751257838678253823777956596893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH3)) = q11EdgeS002G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 2 3 q11EdgeS002G006082F04AtanH3 q11EdgeS002G006082F04AtanH2 q11EdgeS002G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1b02e4a4baadd6d : q11EdgeS002G006082F04AtanH1 = N3.frac (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanH1_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 1 5 = q11EdgeS002G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH1 = N3.frac (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1b02e4a4baadd6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH2 = N3.frac (1224003042782893702372527047782284404742753820751257838678253823777956596893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24605fb9a0a495ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-583503240383517216361 : Int) * (1224003042782893702372527047782284404742753820751257838678253823777956596893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-714209741703103331695454602971066559575511174207300994564177987796091820865965579913079941366373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH2) = N3.frac (-714209741703103331695454602971066559575511174207300994564177987796091820865965579913079941366373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-714209741703103331695454602971066559575511174207300994564177987796091820865965579913079941366373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH2)) = N3.frac (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH2)) = q11EdgeS002G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 1 4 q11EdgeS002G006082F04AtanH2 q11EdgeS002G006082F04AtanH1 q11EdgeS002G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa9339ce2ce1575c : q11EdgeS002G006082F04AtanH0 = N3.frac (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanH0_exact : hsum (-q11EdgeS002G006082F04AtanDown ^ 2) 0 6 = q11EdgeS002G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge8 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (-583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F04AtanH0 = N3.frac (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa9339ce2ce1575c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F04AtanH1 = N3.frac (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1b02e4a4baadd6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-583503240383517216361 : Int) * (2466350816746948041834554616022861625806548212147726648294268879046867691455773869696608130470378907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1439123693494378442330586496752983834769099594471220029722883773823173879097490865558693279386933098063598703977569697427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH1) = N3.frac (-1439123693494378442330586496752983834769099594471220029722883773823173879097490865558693279386933098063598703977569697427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1439123693494378442330586496752983834769099594471220029722883773823173879097490865558693279386933098063598703977569697427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH1)) = N3.frac (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F04AtanDown ^ 2)) * q11EdgeS002G006082F04AtanH1)) = q11EdgeS002G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F04AtanDown ^ 2) 0 5 q11EdgeS002G006082F04AtanH1 q11EdgeS002G006082F04AtanH0 q11EdgeS002G006082F04AtanH1_exact hBridge33
theorem q11EdgeS002G006082F04AtanP0_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24b4889408d97b9d : q11EdgeS002G006082F04AtanP1 = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP1_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP1 = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24b4889408d97b9d
  have hBridge2 : q11EdgeS002G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP0 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (583503240383517216361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (583503240383517216361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP0 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 0 q11EdgeS002G006082F04AtanP0 q11EdgeS002G006082F04AtanP1 q11EdgeS002G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e570ced365ff1ade : q11EdgeS002G006082F04AtanP2 = N3.frac (340476031538064676831934474525290086082321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP2_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP2 = N3.frac (340476031538064676831934474525290086082321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e570ced365ff1ade
  have hBridge2 : q11EdgeS002G006082F04AtanP1 = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24b4889408d97b9d
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (583503240383517216361 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (340476031538064676831934474525290086082321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP1 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (340476031538064676831934474525290086082321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340476031538064676831934474525290086082321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (340476031538064676831934474525290086082321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP1 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 1 q11EdgeS002G006082F04AtanP1 q11EdgeS002G006082F04AtanP2 q11EdgeS002G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_839a6e6077ddc28b : q11EdgeS002G006082F04AtanP3 = N3.frac (198668867675381342114105311624968785069603730930361817814053881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP3_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP3 = N3.frac (198668867675381342114105311624968785069603730930361817814053881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_839a6e6077ddc28b
  have hBridge2 : q11EdgeS002G006082F04AtanP2 = N3.frac (340476031538064676831934474525290086082321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e570ced365ff1ade
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340476031538064676831934474525290086082321 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (198668867675381342114105311624968785069603730930361817814053881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP2 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (198668867675381342114105311624968785069603730930361817814053881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198668867675381342114105311624968785069603730930361817814053881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (198668867675381342114105311624968785069603730930361817814053881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP2 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 2 q11EdgeS002G006082F04AtanP2 q11EdgeS002G006082F04AtanP3 q11EdgeS002G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ea73936398392b7 : q11EdgeS002G006082F04AtanP4 = N3.frac (115923928051909212467583004331136838935389884547364855586542558204680206345988747041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP4_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP4 = N3.frac (115923928051909212467583004331136838935389884547364855586542558204680206345988747041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea73936398392b7
  have hBridge2 : q11EdgeS002G006082F04AtanP3 = N3.frac (198668867675381342114105311624968785069603730930361817814053881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_839a6e6077ddc28b
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198668867675381342114105311624968785069603730930361817814053881 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (115923928051909212467583004331136838935389884547364855586542558204680206345988747041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP3 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (115923928051909212467583004331136838935389884547364855586542558204680206345988747041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115923928051909212467583004331136838935389884547364855586542558204680206345988747041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (115923928051909212467583004331136838935389884547364855586542558204680206345988747041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP3 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 3 q11EdgeS002G006082F04AtanP3 q11EdgeS002G006082F04AtanP4 q11EdgeS002G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac279190285bd590 : q11EdgeS002G006082F04AtanP5 = N3.frac (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP5_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP5 = N3.frac (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac279190285bd590
  have hBridge2 : q11EdgeS002G006082F04AtanP4 = N3.frac (115923928051909212467583004331136838935389884547364855586542558204680206345988747041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea73936398392b7
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115923928051909212467583004331136838935389884547364855586542558204680206345988747041 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP4 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP4 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 4 q11EdgeS002G006082F04AtanP4 q11EdgeS002G006082F04AtanP5 q11EdgeS002G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d526ba0f3e0688ea : q11EdgeS002G006082F04AtanP6 = N3.frac (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanP6_exact : (q11EdgeS002G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G006082F04AtanP6 = N3.frac (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d526ba0f3e0688ea
  have hBridge2 : q11EdgeS002G006082F04AtanP5 = N3.frac (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac279190285bd590
  have hBridge3 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24155811731 : Int) * (24155811731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (583503240383517216361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F04AtanDown ^ 2) = (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanDown) := pow_two q11EdgeS002G006082F04AtanDown
  have hBridge10 : (q11EdgeS002G006082F04AtanDown ^ 2) = N3.frac (583503240383517216361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67641987656274735856784140673211528172949155443694857948722220982711045421671769321972604363394495537801 : Int) * (583503240383517216361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F04AtanP5 * (q11EdgeS002G006082F04AtanDown ^ 2)) = N3.frac (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F04AtanP5 * (q11EdgeS002G006082F04AtanDown ^ 2)) = q11EdgeS002G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F04AtanDown ^ 2) 5 q11EdgeS002G006082F04AtanP5 q11EdgeS002G006082F04AtanP6 q11EdgeS002G006082F04AtanP5_exact hBridge19
def q11EdgeS002G006082F04AtanSeries : QI := ⟨((3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Rat) / (45045 * 2 ^ 520)), ((3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F04AtanShifted : QI := ⟨((3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Rat) / (45045 * 2 ^ 520)), ((3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F04AtanPositive : QI := ⟨((4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082F04AtanValue : QI := ⟨((851478449845 : Rat) / 549755813888), ((425739224923 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b8442a3d8f8d1a0 : q11EdgeS002G006082F04AtanSeries.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1503cda659d9a183 : q11EdgeS002G006082F04AtanSeries.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanSeries_exact : atser q11EdgeS002G006082F04AtanRatio = q11EdgeS002G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082F04AtanRatio q11EdgeS002G006082F04AtanDown q11EdgeS002G006082F04AtanUp q11EdgeS002G006082F04AtanH0 q11EdgeS002G006082F04AtanP6 q11EdgeS002G006082F04AtanSeries
    q11EdgeS002G006082F04AtanDown_exact q11EdgeS002G006082F04AtanUp_exact q11EdgeS002G006082F04AtanH0_exact q11EdgeS002G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04AtanDown = N3.frac (24155811731) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F04AtanUp = N3.frac (6038952933) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082F04AtanH0 = N3.frac (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa9339ce2ce1575c
  have hBridge7 : q11EdgeS002G006082F04AtanP6 = N3.frac (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d526ba0f3e0688ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24155811731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24155811731 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24155811731 : Int) * (8946056703877643884715429344493683160717661472558788251928511786639520836409257248526162455836290652827340892181592494850413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (216099261473718783339049379756422151949060845377722311843079728389078706488353668160945057511102039167092329440896118169369163435594903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) = N3.frac (216099261473718783339049379756422151949060845377722311843079728389078706488353668160945057511102039167092329440896118169369163435594903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24155811731 : Int) * (39469318983418181517637331234279115882508638403683975460170911592591139655447489663231408270659475123423045388807275171162161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) = N3.frac (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat)) = N3.frac (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((216099261473718783339049379756422151949060845377722311843079728389078706488353668160945057511102039167092329440896118169369163435594903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) - ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat))) = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((216099261473718783339049379756422151949060845377722311843079728389078706488353668160945057511102039167092329440896118169369163435594903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (953413438514233903582431229232532176763010585260546488037512629513276943975717768861586491272046572292685072678696233677703961587110691 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3396223698338009992157950154481208868673605740543653808170980376277998880972958481864431865755588804294029464272941414625832234784710402831421250468231585416379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) + ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat))) = N3.frac (3396223698338009992157950154481208868673605740543653808170980376277998880972958481864431865755588804294029464272941414625832234784710402831421250468231585416379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6038952933 : Int) * 1099511627776 - (24155811731 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082F04AtanUp - q11EdgeS002G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3396223698338009992157950154481208868673605740543653808170980376277998880972958481864431865755588804294029464272941414625832234784710402831421250468231585416379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) + ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F04AtanUp - q11EdgeS002G006082F04AtanDown)) = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082F04AtanSeries.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b8442a3d8f8d1a0
  have hBridge52 : q11EdgeS002G006082F04AtanSeries.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1503cda659d9a183
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) - ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat))) = q11EdgeS002G006082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanH0) + ((q11EdgeS002G006082F04AtanDown * q11EdgeS002G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F04AtanUp - q11EdgeS002G006082F04AtanDown)) = q11EdgeS002G006082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_045d92e9e5a37e6d : q11EdgeS002G006082F04AtanShifted.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4ed40836e6cb9c2 : q11EdgeS002G006082F04AtanShifted.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanShifted_exact : atanS q11EdgeS002G006082F04AtanReduced = q11EdgeS002G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082F04AtanReduced q11EdgeS002G006082F04AtanRatio q11EdgeS002G006082F04AtanIndex q11EdgeS002G006082F04AtanSeries q11EdgeS002G006082F04AtanShifted
    q11EdgeS002G006082F04AtanIndex_exact q11EdgeS002G006082F04AtanRatio_exact q11EdgeS002G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04AtanSeries.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b8442a3d8f8d1a0
  have hBridge5 : q11EdgeS002G006082F04AtanSeries.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1503cda659d9a183
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082F04AtanSeries.lo) = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082F04AtanSeries.hi) = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082F04AtanShifted.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_045d92e9e5a37e6d
  have hBridge17 : q11EdgeS002G006082F04AtanShifted.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ed40836e6cb9c2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082F04AtanSeries.lo) = q11EdgeS002G006082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082F04AtanSeries.hi) = q11EdgeS002G006082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fe9a1407bb41b220 : q11EdgeS002G006082F04AtanPositive.lo = N3.frac (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_791447c52b5f6565 : q11EdgeS002G006082F04AtanPositive.hi = N3.frac (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F04AtanPositive_exact : atanP q11EdgeS002G006082F04AtanMagnitude = q11EdgeS002G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082F04AtanMagnitude q11EdgeS002G006082F04AtanReduced q11EdgeS002G006082F04AtanShifted q11EdgeS002G006082F04AtanPositive
    q11EdgeS002G006082F04AtanReduced_exact q11EdgeS002G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04AtanMagnitude = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (8657003085656371381469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8466812339681371381468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082F04AtanShifted.lo = N3.frac (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_045d92e9e5a37e6d
  have hBridge24 : q11EdgeS002G006082F04AtanShifted.hi = N3.frac (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ed40836e6cb9c2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3396223698478629155606934024543792915889638916786099411507324001768449606219283351839568208113907992706524460113835818738195996113035856895894791279853426394299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F04AtanShifted.hi) = N3.frac (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3396223698338009992151342999352305227721779492125072360186012712922143293810858519341904856533837080155818669888426131879843927231047037932034762014432908327749 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F04AtanShifted.lo) = N3.frac (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082F04AtanPositive.lo = N3.frac (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe9a1407bb41b220
  have hBridge46 : q11EdgeS002G006082F04AtanPositive.hi = N3.frac (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_791447c52b5f6565
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F04AtanShifted.hi) = q11EdgeS002G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F04AtanShifted.lo) = q11EdgeS002G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082F04AtanValue_exact : atanI q11EdgeS002G006082F04AtanArgument = q11EdgeS002G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082F04AtanArgument q11EdgeS002G006082F04AtanMagnitude q11EdgeS002G006082F04AtanPositive q11EdgeS002G006082F04AtanValue
    q11EdgeS002G006082F04AtanMagnitude_exact q11EdgeS002G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04AtanArgument = N3.frac (8657003085656371381469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (8657003085656371381469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657003085656371381469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F04AtanPositive.lo = N3.frac (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe9a1407bb41b220
  have hBridge10 : q11EdgeS002G006082F04AtanPositive.hi = N3.frac (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_791447c52b5f6565
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702956899690 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1266098692014445485645451940576930092233062800008583929267230973235107074103931372258445537720307359425439576884828841991400372177595779436502119096294979520112748749737951232 rfl
  have hInt13 : (4567496769411913130432632856269494774014334306835722709887124412688488243950738789539673761254113441505783308694103474512191946071357814022829011092808304029611385954485843057 : Int) * 1099511627776 < ((1702956899690 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1682898906639188725049430657295053983998910019271613139578266220282699863077039934235892488456099695751794236845690025980803454244592371165241551408973858879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082F04AtanPositive.lo) = N3.frac (1702956899690) 1099511627776 := root129_rdn_cert (1702956899690 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702956899692 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1266098708365293321590219709967029863765516234677133516200610315558712461608374902400369945000972814520170612123432547178158600098370817332689409993351882425878453218101428223 rfl
  have hInt17 : (4567496769414595228139020434312344237948207649891401658194182090369146475549094251590973721072389645705008878185669135712347830809298830355256330221589405420791300290898905999 : Int) * 1099511627776 ≤ (1702956899692 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1682898890288340889104662887904954212466456584603063552644886877959094475572596404093968081175434240657063201607086320794045226323817333269054260511916955974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082F04AtanPositive.hi) = N3.frac (1702956899692) 1099511627776 := root129_rup_cert (1702956899692 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082F04AtanValue.lo = N3.frac (851478449845) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G006082F04AtanValue.hi = N3.frac (425739224923) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702956899690 : Int) * 549755813888 = (851478449845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082F04AtanPositive.lo) = q11EdgeS002G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702956899692 : Int) * 274877906944 = (425739224923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082F04AtanPositive.hi) = q11EdgeS002G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082F04 : EV := ⟨⟨((1829159560537 : Rat) / 274877906944), ((3658319121199 : Rat) / 549755813888)⟩, ⟨((1061612271457 : Rat) / 549755813888), ((1061612271475 : Rat) / 549755813888)⟩, ⟨((851478449845 : Rat) / 549755813888), ((425739224923 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G006082F04AtU_exact : edge q11EdgeS002G006082F04U q11EdgeS002G006082Y = q11EdgeS002G006082F04 := by
  refine q11Edge082_exact q11EdgeS002G006082F04U q11EdgeS002G006082Y q11EdgeS002G006082F04LogArgument q11EdgeS002G006082F04AtanArgument q11EdgeS002G006082F04LogValue q11EdgeS002G006082F04AtanValue q11EdgeS002G006082F04
    q11EdgeS002G006082F04LogArgument_exact q11EdgeS002G006082F04AtanArgument_exact q11EdgeS002G006082F04LogValue_exact q11EdgeS002G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F04U = N3.frac (8657003085656371381469) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (8657003085656371381469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657003085656371381469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082F04LogValue.lo = N3.frac (1061612271457) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G006082F04LogValue.hi = N3.frac (1061612271475) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061612271457 : Int) * (549755813888 : Int) = (1061612271457 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) = N3.frac (1061612271457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061612271475 : Int) * (549755813888 : Int) = (1061612271475 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) = N3.frac (1061612271475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082F04AtanValue.lo = N3.frac (851478449845) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G006082F04AtanValue.hi = N3.frac (425739224923) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061612271457 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511856457569 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (511856457569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8657003085656371381469 : Int) * (511856457569 : Int) * (690228432330996787786169712640000 : Int) = (4431142932587972530533393111388861 : Int) * 1255518204436151405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (4431142932587972530533393111388861) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (851478449845 : Int) * (2156963851034364961831780352 : Int) = (506072879867678666012109375 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.lo) = N3.frac (506072879867678666012109375) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4431142932587972530533393111388861 : Int) * 2156963851034364961831780352 + (506072879867678666012109375 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (4593086254145629703657268111388861 : Int) * 690228432330996787786169712640000 * 2156963851034364961831780352 := rfl
  have hBridge57 : ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.lo)) = N3.frac (4593086254145629703657268111388861) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061612271475 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511856457587 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (511856457587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8657003085656371381469 : Int) * (511856457587 : Int) * (690228432330996787786169712640000 : Int) = (4431142932743798586075207796255303 : Int) * 1255518204436151405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (4431142932743798586075207796255303) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (63440113265716616524464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (425739224923 : Int) * (63440113265716616524464128 : Int) = (14884496466713912120390625 : Int) * 251103640887230281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.hi) = N3.frac (14884496466713912120390625) (63440113265716616524464128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (63440113265716616524464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4431142932743798586075207796255303 : Int) * 63440113265716616524464128 + (14884496466713912120390625 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (4593086254301645949945057796255303 : Int) * 690228432330996787786169712640000 * 63440113265716616524464128 := rfl
  have hBridge77 : ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.hi)) = N3.frac (4593086254301645949945057796255303) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7316638242148 : Int) * 690228432330996787786169712640000 ≤ (4593086254145629703657268111388861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397636144303998770095945873883136 rfl
  have hInt80 : (4593086254145629703657268111388861 : Int) * 1099511627776 < ((7316638242148 : Int)+1) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292592288026998017690223838756863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.lo))) = N3.frac (7316638242148) 1099511627776 := root129_rdn_cert (7316638242148 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7316638242398 : Int)-1) * 690228432330996787786169712640000 < (4593086254301645949945057796255303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72433409274752371983404004016127 rfl
  have hInt84 : (4593086254301645949945057796255303 : Int) * 1099511627776 ≤ (7316638242398 : Int) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617795023056244415802765708623872 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.hi))) = N3.frac (7316638242398) 1099511627776 := root129_rup_cert (7316638242398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082F04.g.lo = N3.frac (1829159560537) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7316638242148 : Int) * 274877906944 = (1829159560537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.lo))) = q11EdgeS002G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082F04.g.hi = N3.frac (3658319121199) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7316638242398 : Int) * 549755813888 = (3658319121199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F04AtanValue.hi))) = q11EdgeS002G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082F04.l.lo = N3.frac (1061612271457) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061612271457 : Int) * 549755813888 = (1061612271457 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.lo) = q11EdgeS002G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082F04.l.hi = N3.frac (1061612271475) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061612271475 : Int) * 549755813888 = (1061612271475 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F04LogValue.hi) = q11EdgeS002G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082F04.a.lo = N3.frac (851478449845) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851478449845 : Int) * 549755813888 = (851478449845 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G006082F04AtanValue.lo = q11EdgeS002G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082F04.a.hi = N3.frac (425739224923) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425739224923 : Int) * 274877906944 = (425739224923 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G006082F04AtanValue.hi = q11EdgeS002G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082F04_exact : edge (q11EdgeS002G006082X + frequencyEdge 4) q11EdgeS002G006082Y = q11EdgeS002G006082F04 := by
  rw [q11EdgeS002G006082F04U_exact]
  exact q11EdgeS002G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
