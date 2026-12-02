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
def q11EdgeS002G006082E2U : Rat := ((496134756821387248969 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082E2LogArgument : Rat := ((282322216780744040072794145896861991562961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082E2AtanArgument : Rat := ((496134756821387248969 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082E2U_exact : q11EdgeS002G006082X - 2 = q11EdgeS002G006082E2U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 1 - (2 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (496134756821387248969 : Int) * 1255518204436151405000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082X - (2 : Rat)) = N3.frac (496134756821387248969) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082E2U = N3.frac (496134756821387248969) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (496134756821387248969 : Int) * 1255518204436151405000 = (496134756821387248969 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - (2 : Rat)) = q11EdgeS002G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082E2LogArgument_exact : q11EdgeS002G006082E2U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082E2LogArgument := by
  have hBridge1 : q11EdgeS002G006082E2U = N3.frac (496134756821387248969) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (496134756821387248969 : Int) * (496134756821387248969 : Int) * (1576325961670577673545581288083474025000000 : Int) = (246149696926217061372169145896861991562961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082E2U * q11EdgeS002G006082E2U) = N3.frac (246149696926217061372169145896861991562961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2U ^ 2) = (q11EdgeS002G006082E2U * q11EdgeS002G006082E2U) := pow_two q11EdgeS002G006082E2U
  have hBridge8 : (q11EdgeS002G006082E2U ^ 2) = N3.frac (246149696926217061372169145896861991562961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((246149696926217061372169145896861991562961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082E2U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082E2LogArgument = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 = (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082E2U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082E2AtanArgument_exact : q11EdgeS002G006082E2U / q11EdgeS002G006082Y = q11EdgeS002G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G006082E2U = N3.frac (496134756821387248969) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (496134756821387248969 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (496134756821387248969 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082E2U / q11EdgeS002G006082Y) = N3.frac (496134756821387248969) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082E2AtanArgument = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (496134756821387248969 : Int) * 190190745975000000000 = (496134756821387248969 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082E2U / q11EdgeS002G006082Y) = q11EdgeS002G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082E2LogK : Int := -2
def q11EdgeS002G006082E2LogDown : Rat := ((787696371633 : Rat) / 1099511627776)
def q11EdgeS002G006082E2LogUp : Rat := ((393848185817 : Rat) / 549755813888)
def q11EdgeS002G006082E2LogY : Rat := ((-311815256143 : Rat) / 1887207999409)
theorem q11EdgeS002G006082E2LogK_exact : logRed q11EdgeS002G006082E2LogArgument = q11EdgeS002G006082E2LogK := by
  have hBridge1 : q11EdgeS002G006082E2LogArgument = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (481140500536588626382205075854949243022641 : Int) * 282322216780744040072794145896861991562961 + (-86172946457424242316475617977784653296780 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082E2LogArgument.num = (282322216780744040072794145896861991562961 : Int) ∧ q11EdgeS002G006082E2LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (481140500536588626382205075854949243022641) (-86172946457424242316475617977784653296780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 282322216780744040072794145896861991562961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (282322216780744040072794145896861991562961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 282322216780744040072794145896861991562961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197040745208822209193197661010434253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282322216780744040072794145896861991562961 : Int) * 8 * (197040745208822209193197661010434253125000 : Int) = (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G006082E2LogArgument / pow2z (-3 : Int)) = N3.frac (282322216780744040072794145896861991562961) (197040745208822209193197661010434253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (197040745208822209193197661010434253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197040745208822209193197661010434253124999 rfl
  have hInt42 : (4 : Int) * 197040745208822209193197661010434253125000 < (282322216780744040072794145896861991562961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58803669506943283445591793648848962188882 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 282322216780744040072794145896861991562961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G006082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G006082E2LogDown_exact : rdn (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK) = q11EdgeS002G006082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G006082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G006082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G006082E2LogArgument = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := rfl
  have hInt11 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (282322216780744040072794145896861991562961 : Int) * 4 * (394081490417644418386395322020868506250000 : Int) = (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK) = N3.frac (282322216780744040072794145896861991562961) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (394081490417644418386395322020868506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (787696371633 : Int) * 394081490417644418386395322020868506250000 ≤ (282322216780744040072794145896861991562961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221255827110277121819612273290844294154736 rfl
  have hInt19 : (282322216780744040072794145896861991562961 : Int) * 1099511627776 < ((787696371633 : Int)+1) * 394081490417644418386395322020868506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172825663307367296566783048730024212095263 rfl
  have hBridge20 : (rdn (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK)) = N3.frac (787696371633) 1099511627776 := root129_rdn_cert (787696371633 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G006082E2LogDown = N3.frac (787696371633) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (787696371633 : Int) * 1099511627776 = (787696371633 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK)) = q11EdgeS002G006082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G006082E2LogUp_exact : rup (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK) = q11EdgeS002G006082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G006082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G006082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G006082E2LogArgument = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := rfl
  have hInt18 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282322216780744040072794145896861991562961 : Int) * 4 * (394081490417644418386395322020868506250000 : Int) = (282322216780744040072794145896861991562961 : Int) * 1576325961670577673545581288083474025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK) = N3.frac (282322216780744040072794145896861991562961) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (394081490417644418386395322020868506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((787696371634 : Int)-1) * 394081490417644418386395322020868506250000 < (282322216780744040072794145896861991562961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221255827110277121819612273290844294154735 rfl
  have hInt26 : (282322216780744040072794145896861991562961 : Int) * 1099511627776 ≤ (787696371634 : Int) * 394081490417644418386395322020868506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172825663307367296566783048730024212095264 rfl
  have hBridge27 : (rup (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK)) = N3.frac (787696371634) 1099511627776 := root129_rup_cert (787696371634 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G006082E2LogUp = N3.frac (393848185817) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787696371634 : Int) * 549755813888 = (393848185817 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G006082E2LogArgument / pow2z q11EdgeS002G006082E2LogK)) = q11EdgeS002G006082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G006082E2LogY_exact : logCoordinate q11EdgeS002G006082E2LogDown = q11EdgeS002G006082E2LogY := by
  have hBridge1 : q11EdgeS002G006082E2LogDown = N3.frac (787696371633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((787696371633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311815256143 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082E2LogDown - (1 : Rat)) = N3.frac (-311815256143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((787696371633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887207999409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082E2LogDown + (1 : Rat)) = N3.frac (1887207999409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311815256143 : Int) * 1099511627776 * (1887207999409 : Int) = (-311815256143 : Int) * 1099511627776 * (1887207999409 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082E2LogDown - (1 : Rat)) / (q11EdgeS002G006082E2LogDown + (1 : Rat))) = N3.frac (-311815256143) (1887207999409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082E2LogDown = ((q11EdgeS002G006082E2LogDown - (1 : Rat)) / (q11EdgeS002G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082E2LogDown = N3.frac (-311815256143) (1887207999409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt23 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311815256143 : Int) * 1887207999409 = (-311815256143 : Int) * 1887207999409 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082E2LogDown = q11EdgeS002G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082E2LogH0 : Rat := ((2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348 : Rat) / 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465)
def q11EdgeS002G006082E2LogH1 : Rat := ((188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267 : Rat) / 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265)
def q11EdgeS002G006082E2LogH2 : Rat := ((31931491947698081912551867541829231649977738820889393246712040578297760437088 : Rat) / 156538746355434106756807685011367100265132825987143637202982425338914615217065)
def q11EdgeS002G006082E2LogH3 : Rat := ((1283041592501035652649491164393679035267850019668015 : Rat) / 8790474321239624298037200324783062025330563175353973)
def q11EdgeS002G006082E2LogH4 : Rat := ((40052153149038243880970132 : Rat) / 352593849270298694290578819)
def q11EdgeS002G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082E2LogP1 : Rat := ((97228753963524699236449 : Rat) / 3561554033033320144349281)
def q11EdgeS002G006082E2LogP2 : Rat := ((9453430597299619911299822874883504163610129601 : Rat) / 12684667130215908077975758044420002922554925216961)
def q11EdgeS002G006082E2LogP3 : Rat := ((919145277656101084365413086396264492780495707524644106135966633026849 : Rat) / 45177127375305658515673213567494112630629964209853863550644278597089355041)
def q11EdgeS002G006082E2LogP4 : Rat := ((89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201 : Rat) / 160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521)
def q11EdgeS002G006082E2LogP5 : Rat := ((8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249 : Rat) / 573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401)
def q11EdgeS002G006082E2LogP6 : Rat := ((844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801 : Rat) / 2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681)
theorem q11EdgeS002G006082E2LogH6_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 6 0 = q11EdgeS002G006082E2LogH6 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082E2LogH5_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 5 1 = q11EdgeS002G006082E2LogH5 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3561554033033320144349281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH6)) = q11EdgeS002G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 5 0 q11EdgeS002G006082E2LogH6 q11EdgeS002G006082E2LogH5 q11EdgeS002G006082E2LogH6_exact hBridge32
theorem q11EdgeS002G006082E2LogH4_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 4 2 = q11EdgeS002G006082E2LogH4 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH4 = N3.frac (40052153149038243880970132) (352593849270298694290578819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39177094363366521587842091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (1 : Int) * (39177094363366521587842091 : Int) = (97228753963524699236449 : Int) * 3561554033033320144349281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH5) = N3.frac (97228753963524699236449) (39177094363366521587842091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39177094363366521587842091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352593849270298694290578819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39177094363366521587842091 + (97228753963524699236449 : Int) * 9) * (352593849270298694290578819 : Int) = (40052153149038243880970132 : Int) * 9 * 39177094363366521587842091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH5)) = N3.frac (40052153149038243880970132) (352593849270298694290578819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352593849270298694290578819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352593849270298694290578819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40052153149038243880970132 : Int) * 352593849270298694290578819 = (40052153149038243880970132 : Int) * 352593849270298694290578819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH5)) = q11EdgeS002G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 4 1 q11EdgeS002G006082E2LogH5 q11EdgeS002G006082E2LogH4 q11EdgeS002G006082E2LogH5_exact hBridge32
theorem q11EdgeS002G006082E2LogH3_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 3 3 = q11EdgeS002G006082E2LogH3 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH3 = N3.frac (1283041592501035652649491164393679035267850019668015) (8790474321239624298037200324783062025330563175353973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH4 = N3.frac (40052153149038243880970132) (352593849270298694290578819) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352593849270298694290578819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1255782045891374899719600046397580289332937596479139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (40052153149038243880970132 : Int) * (1255782045891374899719600046397580289332937596479139 : Int) = (3894220944237250418555873999442677990701774741268 : Int) * 3561554033033320144349281 * 352593849270298694290578819 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH4) = N3.frac (3894220944237250418555873999442677990701774741268) (1255782045891374899719600046397580289332937596479139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1255782045891374899719600046397580289332937596479139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8790474321239624298037200324783062025330563175353973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1255782045891374899719600046397580289332937596479139 + (3894220944237250418555873999442677990701774741268 : Int) * 7) * (8790474321239624298037200324783062025330563175353973 : Int) = (1283041592501035652649491164393679035267850019668015 : Int) * 7 * 1255782045891374899719600046397580289332937596479139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH4)) = N3.frac (1283041592501035652649491164393679035267850019668015) (8790474321239624298037200324783062025330563175353973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8790474321239624298037200324783062025330563175353973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8790474321239624298037200324783062025330563175353973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1283041592501035652649491164393679035267850019668015 : Int) * 8790474321239624298037200324783062025330563175353973 = (1283041592501035652649491164393679035267850019668015 : Int) * 8790474321239624298037200324783062025330563175353973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH4)) = q11EdgeS002G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 3 2 q11EdgeS002G006082E2LogH4 q11EdgeS002G006082E2LogH3 q11EdgeS002G006082E2LogH4_exact hBridge32
theorem q11EdgeS002G006082E2LogH2_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 2 4 = q11EdgeS002G006082E2LogH2 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH2 = N3.frac (31931491947698081912551867541829231649977738820889393246712040578297760437088) (156538746355434106756807685011367100265132825987143637202982425338914615217065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH3 = N3.frac (1283041592501035652649491164393679035267850019668015) (8790474321239624298037200324783062025330563175353973) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8790474321239624298037200324783062025330563175353973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31307749271086821351361537002273420053026565197428727440596485067782923043413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (1283041592501035652649491164393679035267850019668015 : Int) * (31307749271086821351361537002273420053026565197428727440596485067782923043413 : Int) = (124748535322252112238066107911162319390234724692133161223111102102967478735 : Int) * 3561554033033320144349281 * 8790474321239624298037200324783062025330563175353973 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH3) = N3.frac (124748535322252112238066107911162319390234724692133161223111102102967478735) (31307749271086821351361537002273420053026565197428727440596485067782923043413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31307749271086821351361537002273420053026565197428727440596485067782923043413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156538746355434106756807685011367100265132825987143637202982425338914615217065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31307749271086821351361537002273420053026565197428727440596485067782923043413 + (124748535322252112238066107911162319390234724692133161223111102102967478735 : Int) * 5) * (156538746355434106756807685011367100265132825987143637202982425338914615217065 : Int) = (31931491947698081912551867541829231649977738820889393246712040578297760437088 : Int) * 5 * 31307749271086821351361537002273420053026565197428727440596485067782923043413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH3)) = N3.frac (31931491947698081912551867541829231649977738820889393246712040578297760437088) (156538746355434106756807685011367100265132825987143637202982425338914615217065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156538746355434106756807685011367100265132825987143637202982425338914615217065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156538746355434106756807685011367100265132825987143637202982425338914615217065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31931491947698081912551867541829231649977738820889393246712040578297760437088 : Int) * 156538746355434106756807685011367100265132825987143637202982425338914615217065 = (31931491947698081912551867541829231649977738820889393246712040578297760437088 : Int) * 156538746355434106756807685011367100265132825987143637202982425338914615217065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH3)) = q11EdgeS002G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 2 3 q11EdgeS002G006082E2LogH3 q11EdgeS002G006082E2LogH2 q11EdgeS002G006082E2LogH3_exact hBridge32
theorem q11EdgeS002G006082E2LogH1_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 1 5 = q11EdgeS002G006082E2LogH1 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH1 = N3.frac (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267) (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH2 = N3.frac (31931491947698081912551867541829231649977738820889393246712040578297760437088) (156538746355434106756807685011367100265132825987143637202982425338914615217065) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156538746355434106756807685011367100265132825987143637202982425338914615217065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (31931491947698081912551867541829231649977738820889393246712040578297760437088 : Int) * (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) = (3104659174271006899926160586123377797545324886658820204808086962304617891662752031481250794101020512 : Int) * 3561554033033320144349281 * 156538746355434106756807685011367100265132825987143637202982425338914615217065 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH2) = N3.frac (3104659174271006899926160586123377797545324886658820204808086962304617891662752031481250794101020512) (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 + (3104659174271006899926160586123377797545324886658820204808086962304617891662752031481250794101020512 : Int) * 3) * (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) = (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267 : Int) * 3 * 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH2)) = N3.frac (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267) (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267 : Int) * 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 = (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267 : Int) * 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH2)) = q11EdgeS002G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 1 4 q11EdgeS002G006082E2LogH2 q11EdgeS002G006082E2LogH1 q11EdgeS002G006082E2LogH2_exact hBridge32
theorem q11EdgeS002G006082E2LogH0_exact : hsum (q11EdgeS002G006082E2LogY ^ 2) 0 6 = q11EdgeS002G006082E2LogH0 := by
  have hBridge1 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt2 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge6 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge8 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082E2LogH0 = N3.frac (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348) (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082E2LogH1 = N3.frac (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267) (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265) := rfl
  have hInt19 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97228753963524699236449 : Int) * (188945060310329769570019330667139621824148366260442354644573194738249747243875355185042461719098247267 : Int) * (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) = (18370892781536388921793534087670042197152204964490965343608142361305158084082346494719258489251369954517334331382809101034883 : Int) * 3561554033033320144349281 * 557521203408176288010279510243048732079809124121350603319295323327835388056637809460683632774991680265 := rfl
  have hBridge23 : ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH1) = N3.frac (18370892781536388921793534087670042197152204964490965343608142361305158084082346494719258489251369954517334331382809101034883) (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 + (18370892781536388921793534087670042197152204964490965343608142361305158084082346494719258489251369954517334331382809101034883 : Int) * 1) * (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) = (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348 : Int) * 1 * 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH1)) = N3.frac (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348) (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348 : Int) * 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 = (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348 : Int) * 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082E2LogY ^ 2) * q11EdgeS002G006082E2LogH1)) = q11EdgeS002G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 0 5 q11EdgeS002G006082E2LogH1 q11EdgeS002G006082E2LogH0 q11EdgeS002G006082E2LogH1_exact hBridge32
theorem q11EdgeS002G006082E2LogP0_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082E2LogP0 := by
  have hBridge1 : q11EdgeS002G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082E2LogP1_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082E2LogP1 := by
  have hBridge1 : q11EdgeS002G006082E2LogP1 = N3.frac (97228753963524699236449) (3561554033033320144349281) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97228753963524699236449 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP0 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97228753963524699236449 : Int) * 3561554033033320144349281 = (97228753963524699236449 : Int) * 3561554033033320144349281 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP0 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 0 q11EdgeS002G006082E2LogP0 q11EdgeS002G006082E2LogP1 q11EdgeS002G006082E2LogP0_exact hBridge19
theorem q11EdgeS002G006082E2LogP2_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082E2LogP2 := by
  have hBridge1 : q11EdgeS002G006082E2LogP2 = N3.frac (9453430597299619911299822874883504163610129601) (12684667130215908077975758044420002922554925216961) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP1 = N3.frac (97228753963524699236449) (3561554033033320144349281) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12684667130215908077975758044420002922554925216961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97228753963524699236449 : Int) * (97228753963524699236449 : Int) * (12684667130215908077975758044420002922554925216961 : Int) = (9453430597299619911299822874883504163610129601 : Int) * 3561554033033320144349281 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP1 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (9453430597299619911299822874883504163610129601) (12684667130215908077975758044420002922554925216961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12684667130215908077975758044420002922554925216961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12684667130215908077975758044420002922554925216961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9453430597299619911299822874883504163610129601 : Int) * 12684667130215908077975758044420002922554925216961 = (9453430597299619911299822874883504163610129601 : Int) * 12684667130215908077975758044420002922554925216961 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP1 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 1 q11EdgeS002G006082E2LogP1 q11EdgeS002G006082E2LogP2 q11EdgeS002G006082E2LogP1_exact hBridge19
theorem q11EdgeS002G006082E2LogP3_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082E2LogP3 := by
  have hBridge1 : q11EdgeS002G006082E2LogP3 = N3.frac (919145277656101084365413086396264492780495707524644106135966633026849) (45177127375305658515673213567494112630629964209853863550644278597089355041) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP2 = N3.frac (9453430597299619911299822874883504163610129601) (12684667130215908077975758044420002922554925216961) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (12684667130215908077975758044420002922554925216961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45177127375305658515673213567494112630629964209853863550644278597089355041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9453430597299619911299822874883504163610129601 : Int) * (97228753963524699236449 : Int) * (45177127375305658515673213567494112630629964209853863550644278597089355041 : Int) = (919145277656101084365413086396264492780495707524644106135966633026849 : Int) * 12684667130215908077975758044420002922554925216961 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP2 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (919145277656101084365413086396264492780495707524644106135966633026849) (45177127375305658515673213567494112630629964209853863550644278597089355041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45177127375305658515673213567494112630629964209853863550644278597089355041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45177127375305658515673213567494112630629964209853863550644278597089355041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (919145277656101084365413086396264492780495707524644106135966633026849 : Int) * 45177127375305658515673213567494112630629964209853863550644278597089355041 = (919145277656101084365413086396264492780495707524644106135966633026849 : Int) * 45177127375305658515673213567494112630629964209853863550644278597089355041 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP2 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 2 q11EdgeS002G006082E2LogP2 q11EdgeS002G006082E2LogP3 q11EdgeS002G006082E2LogP2_exact hBridge19
theorem q11EdgeS002G006082E2LogP4_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082E2LogP4 := by
  have hBridge1 : q11EdgeS002G006082E2LogP4 = N3.frac (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201) (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP3 = N3.frac (919145277656101084365413086396264492780495707524644106135966633026849) (45177127375305658515673213567494112630629964209853863550644278597089355041) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (45177127375305658515673213567494112630629964209853863550644278597089355041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919145277656101084365413086396264492780495707524644106135966633026849 : Int) * (97228753963524699236449 : Int) * (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 : Int) = (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201 : Int) * 45177127375305658515673213567494112630629964209853863550644278597089355041 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP3 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201) (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201 : Int) * 160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 = (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201 : Int) * 160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP3 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 3 q11EdgeS002G006082E2LogP3 q11EdgeS002G006082E2LogP4 q11EdgeS002G006082E2LogP3_exact hBridge19
theorem q11EdgeS002G006082E2LogP5_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082E2LogP5 := by
  have hBridge1 : q11EdgeS002G006082E2LogP5 = N3.frac (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249) (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP4 = N3.frac (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201) (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89367350057960648482994115303455755868964399360499005925329861174085021202278316056016419201 : Int) * (97228753963524699236449 : Int) * (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 : Int) = (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249 : Int) * 160900780204379881099647766303910167988400901622323406441355071667484960478106149916503212922075521 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP4 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249) (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249 : Int) * 573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 = (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249 : Int) * 573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP4 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 4 q11EdgeS002G006082E2LogP4 q11EdgeS002G006082E2LogP5 q11EdgeS002G006082E2LogP4_exact hBridge19
theorem q11EdgeS002G006082E2LogP6_exact : (q11EdgeS002G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082E2LogP6 := by
  have hBridge1 : q11EdgeS002G006082E2LogP6 = N3.frac (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801) (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681) := rfl
  have hBridge2 : q11EdgeS002G006082E2LogP5 = N3.frac (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249) (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401) := rfl
  have hBridge3 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hInt4 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge8 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge10 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge9.trans hBridge8
  have hInt11 : (573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8689076091157640661227846474569668673500816354063532158860793954012702942986458428151416356796079355830371802657249 : Int) * (97228753963524699236449 : Int) * (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 : Int) = (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801 : Int) * 573056822655116967016832849438641913641687434416655926798448638319078316225978426225280251483332655728138568851230484050401 * 3561554033033320144349281 := rfl
  have hBridge15 : (q11EdgeS002G006082E2LogP5 * (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801) (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801 : Int) * 2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 = (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801 : Int) * 2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 := rfl
  have hBridge19 : (q11EdgeS002G006082E2LogP5 * (q11EdgeS002G006082E2LogY ^ 2)) = q11EdgeS002G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2LogY ^ 2) 5 q11EdgeS002G006082E2LogP5 q11EdgeS002G006082E2LogP6 q11EdgeS002G006082E2LogP5_exact hBridge19
def q11EdgeS002G006082E2LogPositive : QI := ⟨((-1890943446873 : Rat) / 1099511627776), ((-1890943446561 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082E2LogPositive_exact : logPos q11EdgeS002G006082E2LogArgument q11EdgeS002G006082E2LogK = q11EdgeS002G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082E2LogArgument q11EdgeS002G006082E2LogK q11EdgeS002G006082E2LogDown q11EdgeS002G006082E2LogUp q11EdgeS002G006082E2LogY q11EdgeS002G006082E2LogH0 q11EdgeS002G006082E2LogP6 q11EdgeS002G006082E2LogPositive
    q11EdgeS002G006082E2LogDown_exact q11EdgeS002G006082E2LogUp_exact q11EdgeS002G006082E2LogY_exact q11EdgeS002G006082E2LogH0_exact q11EdgeS002G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2LogDown = N3.frac (787696371633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082E2LogUp = N3.frac (393848185817) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082E2LogY = N3.frac (-311815256143) (1887207999409) := rfl
  have hBridge7 : q11EdgeS002G006082E2LogH0 = N3.frac (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348) (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465) := rfl
  have hBridge8 : q11EdgeS002G006082E2LogP6 = N3.frac (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801) (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (787696371633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787696371632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887207999409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887207999408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311815256143 : Int) * 1 < (0 : Int) * 1887207999409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311815256142 rfl
  have hBridge16 : q11EdgeS002G006082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082E2LogY) = N3.frac (311815256143) (1887207999409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311815256143) (1887207999409))
  have hInt18 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311815256143 : Int) * (2004012783281516679635119357392564272965599165218203751700232674136911523807097593365315329878999022052517475400896436335674348 : Int) * (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) = (-624881759332772471537951614203739989378358873929981179322771623038698918246838578596604656958184621257752242190114223907824189150254519764 : Int) * 1887207999409 * 1985641890499980290713325823304894230768446960253712786356624531775606365723015246870596071389747652098000141069513627234639465 := rfl
  have hBridge22 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0) = N3.frac (-624881759332772471537951614203739989378358873929981179322771623038698918246838578596604656958184621257752242190114223907824189150254519764) (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-624881759332772471537951614203739989378358873929981179322771623038698918246838578596604656958184621257752242190114223907824189150254519764 : Int) * (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) = (-1249763518665544943075903228407479978756717747859962358645543246077397836493677157193209313916369242515504484380228447815648378300509039528 : Int) * 1 * 3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) = N3.frac (-1249763518665544943075903228407479978756717747859962358645543246077397836493677157193209313916369242515504484380228447815648378300509039528) (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3851740266232290034970897938023023896130205026177734179417884004657521317823521260599709429500141086063491633855711570431619116845524916039177082708361549996529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311815256143 : Int) * (844828041437511155288564593935709818282262752817730656565369673083729246177588763805293423781897551540023541753375460500645825259554868801 : Int) * (3851740266232290034970897938023023896130205026177734179417884004657521317823521260599709429500141086063491633855711570431619116845524916039177082708361549996529 : Int) = (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 1887207999409 * 2040972837884591938016737833556722923897221861183818794418803286208533484370967349578292977298163337399325440682062022773704738589908699277352111681 := rfl
  have hBridge32 : ((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) = N3.frac (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543) (3851740266232290034970897938023023896130205026177734179417884004657521317823521260599709429500141086063491633855711570431619116845524916039177082708361549996529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1887207999409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311815256143 : Int) * (-311815256143 : Int) * (3561554033033320144349281 : Int) = (97228753963524699236449 : Int) * 1887207999409 * 1887207999409 := rfl
  have hBridge37 : (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) = N3.frac (97228753963524699236449) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082E2LogY ^ 2) = (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogY) := pow_two q11EdgeS002G006082E2LogY
  have hBridge39 : (q11EdgeS002G006082E2LogY ^ 2) = N3.frac (97228753963524699236449) (3561554033033320144349281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3561554033033320144349281 - (97228753963524699236449 : Int) * 1) * (3561554033033320144349281 : Int) = (3464325279069795445112832 : Int) * 1 * 3561554033033320144349281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2)) = N3.frac (3464325279069795445112832) (3561554033033320144349281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3851740266232290034970897938023023896130205026177734179417884004657521317823521260599709429500141086063491633855711570431619116845524916039177082708361549996529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3561554033033320144349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3746589564262469094892274851097000995516126708010745553595013986858928329891654558226878889972445169094091641021163567927855859844065737882881381919381927231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3464325279069795445112832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 3561554033033320144349281 * (3746589564262469094892274851097000995516126708010745553595013986858928329891654558226878889972445169094091641021163567927855859844065737882881381919381927231488 : Int) = (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 3851740266232290034970897938023023896130205026177734179417884004657521317823521260599709429500141086063491633855711570431619116845524916039177082708361549996529 * (3464325279069795445112832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))) = N3.frac (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543) (3746589564262469094892274851097000995516126708010745553595013986858928329891654558226878889972445169094091641021163567927855859844065737882881381919381927231488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3746589564262469094892274851097000995516126708010745553595013986858928329891654558226878889972445169094091641021163567927855859844065737882881381919381927231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * (1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 : Int) = (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 1 * 3746589564262469094892274851097000995516126708010745553595013986858928329891654558226878889972445169094091641021163567927855859844065737882881381919381927231488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2)))) = N3.frac (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543) (1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G006082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G006082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G006082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G006082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((393848185817 : Int) * 1099511627776 - (787696371633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787696371633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (787696371633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (787696371633 : Int) = (1 : Int) * 1099511627776 * (787696371633 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) / q11EdgeS002G006082E2LogDown) = N3.frac (1) (787696371633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1249763518665544943075903228407479978756717747859962358645543246077397836493677157193209313916369242515504484380228447815648378300509039528 : Int) * 1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 - (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185) * (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) = (-721597892066305879932210075887221929502754300804312690607493357435112273248074878309618225196572244709429772225672782233732043092967825684335677320845690961534381 : Int) * 3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 * 1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) = N3.frac (-721597892066305879932210075887221929502754300804312690607493357435112273248074878309618225196572244709429772225672782233732043092967825684335677320845690961534381) (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-721597892066305879932210075887221929502754300804312690607493357435112273248074878309618225196572244709429772225672782233732043092967825684335677320845690961534381 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) * (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Int) = (-354868056697239519215946685240632862714807910700748232927471190442035028751896598211436348332414770861172748554311520030666222219020488474854210291378302253307382815123136334877 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogK : Rat) * L2.hi)) = N3.frac (-354868056697239519215946685240632862714807910700748232927471190442035028751896598211436348332414770861172748554311520030666222219020488474854210291378302253307382815123136334877) (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1249763518665544943075903228407479978756717747859962358645543246077397836493677157193209313916369242515504484380228447815648378300509039528 : Int) * 1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 + (263430272137626558814723617936864141462203744543488979668914309236087207582525144052066296315825832800036984788078824550859457020231720873346574294543 : Int) * 3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185) * (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) = (-721597891457781951294292725025210372068598134026622040712033814399920218912713428793985142436299100219872098457587347373269958380482479967600402103415104341140051 : Int) * 3747319259713172447191025848536007269886866760582336646604568412626413439964016795873861859794780608829221787837596590054146921768048076185 * 1873294782131234547446137425548500497758063354005372776797506993429464164945827279113439444986222584547045820510581783963927929922032868941440690959690963615744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) = N3.frac (-721597891457781951294292725025210372068598134026622040712033814399920218912713428793985142436299100219872098457587347373269958380482479967600402103415104341140051) (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787696371633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-721597891457781951294292725025210372068598134026622040712033814399920218912713428793985142436299100219872098457587347373269958380482479967600402103415104341140051 : Int) * 787696371633 + (1 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) * (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) = (-721597891455035137228263668001023706582236056040047988299172272373265681393536881945486742597566651037315883846572268729576197883241105264978904591313507934397011 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 * 787696371633 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) / q11EdgeS002G006082E2LogDown)) = N3.frac (-721597891455035137228263668001023706582236056040047988299172272373265681393536881945486742597566651037315883846572268729576197883241105264978904591313507934397011) (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-721597891455035137228263668001023706582236056040047988299172272373265681393536881945486742597566651037315883846572268729576197883241105264978904591313507934397011 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320) * (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Int) = (-354868056638944198446801318683232981854944741772861104244558153007495328914313033689746595294005494405592425001510512981634056591053973473527320657469832199215729182375783150563 : Int) * 2163655473361575902300288726508518074910563173876205557201120577411031110512430507376022558959087085151837922689721960478336759059947963627363998058443062976184320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) / q11EdgeS002G006082E2LogDown)) + ((q11EdgeS002G006082E2LogK : Rat) * L2.lo)) = N3.frac (-354868056638944198446801318683232981854944741772861104244558153007495328914313033689746595294005494405592425001510512981634056591053973473527320657469832199215729182375783150563) (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1890943446873 : Int) * 206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 ≤ (-354868056697239519215946685240632862714807910700748232927471190442035028751896598211436348332414770861172748554311520030666222219020488474854210291378302253307382815123136334877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102816261949350819946192367722063426781100074297845100678777355530074640727257944238199046280173366840011874787115447009304199175181999482689378127518113201591098561019089256448 rfl
  have hInt115 : (-354868056697239519215946685240632862714807910700748232927471190442035028751896598211436348332414770861172748554311520030666222219020488474854210291378302253307382815123136334877 : Int) * 1099511627776 < ((-1890943446873 : Int)+1) * 206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103526003500323395589952721094438007059705282097514468603861249340819897247331451988304569953565254409362316753576115688901439620665699074912931867984650830408901438980910743551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogK : Rat) * L2.hi))) = N3.frac (-1890943446873) 1099511627776 := root129_rdn_cert (-1890943446873 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1890943446561 : Int)-1) * 206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 < (-354868056638944198446801318683232981854944741772861104244558153007495328914313033689746595294005494405592425001510512981634056591053973473527320657469832199215729182375783150563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26754737707752088100006088166736914821475853889511800881339654397821180297378939116399802960975466541625050325446122855250671597398969326173603694223354087217097201682179162111 rfl
  have hInt119 : (-354868056638944198446801318683232981854944741772861104244558153007495328914313033689746595294005494405592425001510512981634056591053973473527320657469832199215729182375783150563 : Int) * 1099511627776 ≤ (-1890943446561 : Int) * 206342265449674215536145088816501433840805356395359569282638604870894537974589396226503616233738621249374191540691562698205638795847698557602309995502764032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179587527741922127436139000649764519019329502505847768401298950473073357677210457110103813272763154707749141215245439842954967198448729231428706301279409944782902798317820837888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) / q11EdgeS002G006082E2LogDown)) + ((q11EdgeS002G006082E2LogK : Rat) * L2.lo))) = N3.frac (-1890943446561) 1099511627776 := root129_rup_cert (-1890943446561 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082E2LogPositive.lo = N3.frac (-1890943446873) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082E2LogPositive.hi = N3.frac (-1890943446561) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1890943446873 : Int) * 1099511627776 = (-1890943446873 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogK : Rat) * L2.hi))) = q11EdgeS002G006082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1890943446561 : Int) * 1099511627776 = (-1890943446561 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082E2LogY * q11EdgeS002G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082E2LogY) * q11EdgeS002G006082E2LogP6) / ((1 : Rat) - (q11EdgeS002G006082E2LogY ^ 2))))) + ((q11EdgeS002G006082E2LogUp - q11EdgeS002G006082E2LogDown) / q11EdgeS002G006082E2LogDown)) + ((q11EdgeS002G006082E2LogK : Rat) * L2.lo))) = q11EdgeS002G006082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082E2LogValue : QI := ⟨((-1890943446873 : Rat) / 1099511627776), ((-1890943446561 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082E2LogValue_exact : logI q11EdgeS002G006082E2LogArgument = q11EdgeS002G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082E2LogArgument q11EdgeS002G006082E2LogK q11EdgeS002G006082E2LogPositive q11EdgeS002G006082E2LogValue q11EdgeS002G006082E2LogK_exact q11EdgeS002G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2LogArgument = N3.frac (282322216780744040072794145896861991562961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (282322216780744040072794145896861991562961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282322216780744040072794145896861991562960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082E2LogPositive.lo = N3.frac (-1890943446873) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082E2LogPositive.hi = N3.frac (-1890943446561) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082E2LogValue.lo = N3.frac (-1890943446873) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082E2LogValue.hi = N3.frac (-1890943446561) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1890943446873 : Int) * 1099511627776 = (-1890943446873 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082E2LogPositive.lo = q11EdgeS002G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1890943446561 : Int) * 1099511627776 = (-1890943446561 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082E2LogPositive.hi = q11EdgeS002G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082E2AtanMagnitude : Rat := ((496134756821387248969 : Rat) / 190190745975000000000)
def q11EdgeS002G006082E2AtanReduced : Rat := ((190190745975000000000 : Rat) / 496134756821387248969)
def q11EdgeS002G006082E2AtanRatio : Rat := ((-115753264871387248969 : Rat) / 1182460259617774497938)
def q11EdgeS002G006082E2AtanDown : Rat := ((-6727079179 : Rat) / 68719476736)
def q11EdgeS002G006082E2AtanUp : Rat := ((-107633266863 : Rat) / 1099511627776)
def q11EdgeS002G006082E2AtanIndex : Nat := 2
theorem q11EdgeS002G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082E2AtanArgument = q11EdgeS002G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082E2AtanArgument = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (496134756821387248969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496134756821387248969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082E2AtanMagnitude = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (496134756821387248969 : Int) * 190190745975000000000 = (496134756821387248969 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082E2AtanArgument = q11EdgeS002G006082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082E2AtanMagnitude = q11EdgeS002G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G006082E2AtanMagnitude = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (496134756821387248969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305944010846387248968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (496134756821387248969 : Int) = (190190745975000000000 : Int) * 1 * (496134756821387248969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082E2AtanMagnitude) = N3.frac (190190745975000000000) (496134756821387248969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082E2AtanReduced = N3.frac (190190745975000000000) (496134756821387248969) := rfl
  have hInt14 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 496134756821387248969 = (190190745975000000000 : Int) * 496134756821387248969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082E2AtanMagnitude) = q11EdgeS002G006082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082E2AtanIndex_exact : atIdx q11EdgeS002G006082E2AtanReduced = q11EdgeS002G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G006082E2AtanReduced = N3.frac (190190745975000000000) (496134756821387248969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (496134756821387248969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496134756821387248968 rfl
  have hInt12 : (1 : Int) * 496134756821387248969 ≤ (190190745975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1025391210978612751031 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G006082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (496134756821387248969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496134756821387248968 rfl
  have hInt24 : (3 : Int) * 496134756821387248969 ≤ (190190745975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33121697335838253093 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G006082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (496134756821387248969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496134756821387248968 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (190190745975000000000 : Int) * 8 < (5 : Int) * 496134756821387248969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959147816306936244844 rfl
  have hBridge37 : q11EdgeS002G006082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G006082E2AtanIndex]
theorem q11EdgeS002G006082E2AtanRatio_exact : (q11EdgeS002G006082E2AtanReduced - (q11EdgeS002G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082E2AtanReduced * ((q11EdgeS002G006082E2AtanIndex : Rat) / 4)) = q11EdgeS002G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G006082E2AtanReduced = N3.frac (190190745975000000000) (496134756821387248969) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G006082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G006082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (992269513642774497938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 2 - (1 : Int) * 496134756821387248969) * (992269513642774497938 : Int) = (-115753264871387248969 : Int) * 496134756821387248969 * 2 := rfl
  have hBridge16 : (q11EdgeS002G006082E2AtanReduced - ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-115753264871387248969) (992269513642774497938) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (1 : Int) * (496134756821387248969 : Int) = (95095372987500000000 : Int) * 496134756821387248969 * 2 := rfl
  have hBridge22 : (q11EdgeS002G006082E2AtanReduced * ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (95095372987500000000) (496134756821387248969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 496134756821387248969 + (95095372987500000000 : Int) * 1) * (496134756821387248969 : Int) = (591230129808887248969 : Int) * 1 * 496134756821387248969 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082E2AtanReduced * ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (591230129808887248969) (496134756821387248969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (992269513642774497938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (496134756821387248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1182460259617774497938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591230129808887248969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-115753264871387248969 : Int) * 496134756821387248969 * (1182460259617774497938 : Int) = (-115753264871387248969 : Int) * 992269513642774497938 * (591230129808887248969 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082E2AtanReduced - ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082E2AtanReduced * ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-115753264871387248969) (1182460259617774497938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082E2AtanRatio = N3.frac (-115753264871387248969) (1182460259617774497938) := rfl
  have hInt35 : (1182460259617774497938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1182460259617774497938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-115753264871387248969 : Int) * 1182460259617774497938 = (-115753264871387248969 : Int) * 1182460259617774497938 := rfl
  have hBridge38 : ((q11EdgeS002G006082E2AtanReduced - ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082E2AtanReduced * ((q11EdgeS002G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082E2AtanDown_exact : rdn q11EdgeS002G006082E2AtanRatio = q11EdgeS002G006082E2AtanDown := by
  have hBridge1 : q11EdgeS002G006082E2AtanRatio = N3.frac (-115753264871387248969) (1182460259617774497938) := rfl
  have hInt2 : 0 < (1182460259617774497938 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107633266864 : Int) * 1182460259617774497938 ≤ (-115753264871387248969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389171773178603963488 rfl
  have hInt4 : (-115753264871387248969 : Int) * 1099511627776 < ((-107633266864 : Int)+1) * 1182460259617774497938 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793288486439170534449 rfl
  have hBridge5 : (rdn q11EdgeS002G006082E2AtanRatio) = N3.frac (-107633266864) 1099511627776 := root129_rdn_cert (-107633266864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107633266864 : Int) * 68719476736 = (-6727079179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082E2AtanRatio) = q11EdgeS002G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082E2AtanUp_exact : rup q11EdgeS002G006082E2AtanRatio = q11EdgeS002G006082E2AtanUp := by
  have hBridge1 : q11EdgeS002G006082E2AtanRatio = N3.frac (-115753264871387248969) (1182460259617774497938) := rfl
  have hInt2 : 0 < (1182460259617774497938 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107633266863 : Int)-1) * 1182460259617774497938 < (-115753264871387248969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389171773178603963487 rfl
  have hInt4 : (-115753264871387248969 : Int) * 1099511627776 ≤ (-107633266863 : Int) * 1182460259617774497938 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793288486439170534450 rfl
  have hBridge5 : (rup q11EdgeS002G006082E2AtanRatio) = N3.frac (-107633266863) 1099511627776 := root129_rup_cert (-107633266863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082E2AtanUp = N3.frac (-107633266863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107633266863 : Int) * 1099511627776 = (-107633266863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082E2AtanRatio) = q11EdgeS002G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082E2AtanH0 : Rat := ((8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G006082E2AtanH1 : Rat := ((571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G006082E2AtanH2 : Rat := ((72485563728127558160880616129589497472338150832409618826859116095373 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G006082E2AtanH3 : Rat := ((2191447579207432879650818590553295572670764815 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G006082E2AtanH4 : Rat := ((51538748963041279524287 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082E2AtanP1 : Rat := ((45253594280535314041 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G006082E2AtanP2 : Rat := ((2047887795307298487247889132082491749681 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G006082E2AtanP3 : Rat := ((92674283420896436755994259359684267631526354828550896570921 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G006082E2AtanP4 : Rat := ((4193844422168587668008262946474596654246664856328519105751973622549432763601761 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G006082E2AtanP5 : Rat := ((189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G006082E2AtanP6 : Rat := ((8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G006082E2AtanH6_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 6 0 = q11EdgeS002G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082E2AtanH5_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 5 1 = q11EdgeS002G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45253594280535314041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH6)) = q11EdgeS002G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 5 0 q11EdgeS002G006082E2AtanH6 q11EdgeS002G006082E2AtanH5 q11EdgeS002G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7563650835f85577 : q11EdgeS002G006082E2AtanH4 = N3.frac (51538748963041279524287) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanH4_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 4 2 = q11EdgeS002G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH4 = N3.frac (51538748963041279524287) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7563650835f85577
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45253594280535314041 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-45253594280535314041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH5) = N3.frac (-45253594280535314041) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-45253594280535314041 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51538748963041279524287 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH5)) = N3.frac (51538748963041279524287) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51538748963041279524287 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51538748963041279524287 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH5)) = q11EdgeS002G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 4 1 q11EdgeS002G006082E2AtanH5 q11EdgeS002G006082E2AtanH4 q11EdgeS002G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_273bbf5e8a5b728c : q11EdgeS002G006082E2AtanH3 = N3.frac (2191447579207432879650818590553295572670764815) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanH3_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 3 3 = q11EdgeS002G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH3 = N3.frac (2191447579207432879650818590553295572670764815) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_273bbf5e8a5b728c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH4 = N3.frac (51538748963041279524287) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7563650835f85577
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-45253594280535314041 : Int) * (51538748963041279524287 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2332313635299830194459645491270316631613767 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH4) = N3.frac (-2332313635299830194459645491270316631613767) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2332313635299830194459645491270316631613767 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2191447579207432879650818590553295572670764815 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH4)) = N3.frac (2191447579207432879650818590553295572670764815) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2191447579207432879650818590553295572670764815 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2191447579207432879650818590553295572670764815 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH4)) = q11EdgeS002G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 3 2 q11EdgeS002G006082E2AtanH4 q11EdgeS002G006082E2AtanH3 q11EdgeS002G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b09c546f1c0c366e : q11EdgeS002G006082E2AtanH2 = N3.frac (72485563728127558160880616129589497472338150832409618826859116095373) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanH2_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 2 4 = q11EdgeS002G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH2 = N3.frac (72485563728127558160880616129589497472338150832409618826859116095373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b09c546f1c0c366e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH3 = N3.frac (2191447579207432879650818590553295572670764815) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_273bbf5e8a5b728c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-45253594280535314041 : Int) * (2191447579207432879650818590553295572670764815 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-99170879636514444155315411038822424931230056034183054475678267415 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH3) = N3.frac (-99170879636514444155315411038822424931230056034183054475678267415) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-99170879636514444155315411038822424931230056034183054475678267415 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72485563728127558160880616129589497472338150832409618826859116095373 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH3)) = N3.frac (72485563728127558160880616129589497472338150832409618826859116095373) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72485563728127558160880616129589497472338150832409618826859116095373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72485563728127558160880616129589497472338150832409618826859116095373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH3)) = q11EdgeS002G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 2 3 q11EdgeS002G006082E2AtanH3 q11EdgeS002G006082E2AtanH2 q11EdgeS002G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dfbd970ba228bc9e : q11EdgeS002G006082E2AtanH1 = N3.frac (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanH1_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 1 5 = q11EdgeS002G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH1 = N3.frac (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dfbd970ba228bc9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH2 = N3.frac (72485563728127558160880616129589497472338150832409618826859116095373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b09c546f1c0c366e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-45253594280535314041 : Int) * (72485563728127558160880616129589497472338150832409618826859116095373 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3280232292148571281133061358367430552301176534298385786400696713320903160041142262032293 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH2) = N3.frac (-3280232292148571281133061358367430552301176534298385786400696713320903160041142262032293) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3280232292148571281133061358367430552301176534298385786400696713320903160041142262032293 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH2)) = N3.frac (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH2)) = q11EdgeS002G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 1 4 q11EdgeS002G006082E2AtanH2 q11EdgeS002G006082E2AtanH1 q11EdgeS002G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b133770d16e895b0 : q11EdgeS002G006082E2AtanH0 = N3.frac (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanH0_exact : hsum (-q11EdgeS002G006082E2AtanDown ^ 2) 0 6 = q11EdgeS002G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge8 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (-45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082E2AtanH0 = N3.frac (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b133770d16e895b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082E2AtanH1 = N3.frac (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dfbd970ba228bc9e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-45253594280535314041 : Int) * (571128105761155000408333435251210639763725677636638227857335196598278315889434906478647387 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-25845599580325971866895634873912877791986614294700610904305172848231911929364718415175900243473688172949060867 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH1) = N3.frac (-25845599580325971866895634873912877791986614294700610904305172848231911929364718415175900243473688172949060867) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-25845599580325971866895634873912877791986614294700610904305172848231911929364718415175900243473688172949060867 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH1)) = N3.frac (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082E2AtanDown ^ 2)) * q11EdgeS002G006082E2AtanH1)) = q11EdgeS002G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082E2AtanDown ^ 2) 0 5 q11EdgeS002G006082E2AtanH1 q11EdgeS002G006082E2AtanH0 q11EdgeS002G006082E2AtanH1_exact hBridge33
theorem q11EdgeS002G006082E2AtanP0_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_014beb6e4758f8e2 : q11EdgeS002G006082E2AtanP1 = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP1_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP1 = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_014beb6e4758f8e2
  have hBridge2 : q11EdgeS002G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP0 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45253594280535314041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (45253594280535314041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP0 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 0 q11EdgeS002G006082E2AtanP0 q11EdgeS002G006082E2AtanP1 q11EdgeS002G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c12afb9dcd56634 : q11EdgeS002G006082E2AtanP2 = N3.frac (2047887795307298487247889132082491749681) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP2_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP2 = N3.frac (2047887795307298487247889132082491749681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c12afb9dcd56634
  have hBridge2 : q11EdgeS002G006082E2AtanP1 = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_014beb6e4758f8e2
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45253594280535314041 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2047887795307298487247889132082491749681 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP1 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (2047887795307298487247889132082491749681) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2047887795307298487247889132082491749681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2047887795307298487247889132082491749681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP1 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 1 q11EdgeS002G006082E2AtanP1 q11EdgeS002G006082E2AtanP2 q11EdgeS002G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_959a2b42ee16bced : q11EdgeS002G006082E2AtanP3 = N3.frac (92674283420896436755994259359684267631526354828550896570921) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP3_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP3 = N3.frac (92674283420896436755994259359684267631526354828550896570921) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_959a2b42ee16bced
  have hBridge2 : q11EdgeS002G006082E2AtanP2 = N3.frac (2047887795307298487247889132082491749681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c12afb9dcd56634
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2047887795307298487247889132082491749681 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (92674283420896436755994259359684267631526354828550896570921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP2 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (92674283420896436755994259359684267631526354828550896570921) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92674283420896436755994259359684267631526354828550896570921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (92674283420896436755994259359684267631526354828550896570921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP2 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 2 q11EdgeS002G006082E2AtanP2 q11EdgeS002G006082E2AtanP3 q11EdgeS002G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_471e4664c156b5c2 : q11EdgeS002G006082E2AtanP4 = N3.frac (4193844422168587668008262946474596654246664856328519105751973622549432763601761) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP4_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP4 = N3.frac (4193844422168587668008262946474596654246664856328519105751973622549432763601761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_471e4664c156b5c2
  have hBridge2 : q11EdgeS002G006082E2AtanP3 = N3.frac (92674283420896436755994259359684267631526354828550896570921) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_959a2b42ee16bced
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92674283420896436755994259359684267631526354828550896570921 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4193844422168587668008262946474596654246664856328519105751973622549432763601761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP3 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (4193844422168587668008262946474596654246664856328519105751973622549432763601761) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4193844422168587668008262946474596654246664856328519105751973622549432763601761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4193844422168587668008262946474596654246664856328519105751973622549432763601761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP3 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 3 q11EdgeS002G006082E2AtanP3 q11EdgeS002G006082E2AtanP4 q11EdgeS002G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d23ff3dea54477c : q11EdgeS002G006082E2AtanP5 = N3.frac (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP5_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP5 = N3.frac (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1d23ff3dea54477c
  have hBridge2 : q11EdgeS002G006082E2AtanP4 = N3.frac (4193844422168587668008262946474596654246664856328519105751973622549432763601761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_471e4664c156b5c2
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4193844422168587668008262946474596654246664856328519105751973622549432763601761 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP4 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP4 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 4 q11EdgeS002G006082E2AtanP4 q11EdgeS002G006082E2AtanP5 q11EdgeS002G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5a37f55af44d2dd : q11EdgeS002G006082E2AtanP6 = N3.frac (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanP6_exact : (q11EdgeS002G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G006082E2AtanP6 = N3.frac (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b5a37f55af44d2dd
  have hBridge2 : q11EdgeS002G006082E2AtanP5 = N3.frac (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1d23ff3dea54477c
  have hBridge3 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6727079179 : Int) * (-6727079179 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45253594280535314041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082E2AtanDown ^ 2) = (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanDown) := pow_two q11EdgeS002G006082E2AtanDown
  have hBridge10 : (q11EdgeS002G006082E2AtanDown ^ 2) = N3.frac (45253594280535314041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189786533956503327893613643715143022977191893490255155979942132610159684871785589362468536395626201 : Int) * (45253594280535314041 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082E2AtanP5 * (q11EdgeS002G006082E2AtanDown ^ 2)) = N3.frac (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082E2AtanP5 * (q11EdgeS002G006082E2AtanDown ^ 2)) = q11EdgeS002G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082E2AtanDown ^ 2) 5 q11EdgeS002G006082E2AtanP5 q11EdgeS002G006082E2AtanP6 q11EdgeS002G006082E2AtanP5_exact hBridge19
def q11EdgeS002G006082E2AtanSeries : QI := ⟨((-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651 : Rat) / (45045 * 2 ^ 468)), ((-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G006082E2AtanShifted : QI := ⟨((1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853 : Rat) / (4295825958251953125 * 2 ^ 468)), ((239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G006082E2AtanPositive : QI := ⟨((788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Rat) / (859165191650390625 * 2 ^ 468)), ((3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS002G006082E2AtanValue : QI := ⟨((331153577251 : Rat) / 274877906944), ((662307154503 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60e0cce313dda9ce : q11EdgeS002G006082E2AtanSeries.lo = N3.frac (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beed0ba6af443f59 : q11EdgeS002G006082E2AtanSeries.hi = N3.frac (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanSeries_exact : atser q11EdgeS002G006082E2AtanRatio = q11EdgeS002G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082E2AtanRatio q11EdgeS002G006082E2AtanDown q11EdgeS002G006082E2AtanUp q11EdgeS002G006082E2AtanH0 q11EdgeS002G006082E2AtanP6 q11EdgeS002G006082E2AtanSeries
    q11EdgeS002G006082E2AtanDown_exact q11EdgeS002G006082E2AtanUp_exact q11EdgeS002G006082E2AtanH0_exact q11EdgeS002G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2AtanDown = N3.frac (-6727079179) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G006082E2AtanUp = N3.frac (-107633266863) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082E2AtanH0 = N3.frac (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b133770d16e895b0
  have hBridge7 : q11EdgeS002G006082E2AtanP6 = N3.frac (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b5a37f55af44d2dd
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6727079179 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6727079178 rfl
  have hBridge11 : q11EdgeS002G006082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6727079179 : Int) * (8111854449731006162770154633001139922064753417672627741096458043510872360092753538186541129159749867832705630973 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-54569087171863953708291792194272354652987485405794624715347785535149065513706552835513262247997703100745395905354525811167 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) = N3.frac (-54569087171863953708291792194272354652987485405794624715347785535149065513706552835513262247997703100745395905354525811167) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G006082E2AtanDown) = N3.frac (6727079179) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6727079179) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6727079179 : Int) * (8588522807576640164387038350442232591692447106235856405731127168686831923154141338723837116040271312545028516382788241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) = N3.frac (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat)) = N3.frac (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-54569087171863953708291792194272354652987485405794624715347785535149065513706552835513262247997703100745395905354525811167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) - (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat))) = N3.frac (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-54569087171863953708291792194272354652987485405794624715347785535149065513706552835513262247997703100745395905354525811167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (57775672957215439496623182984734448309849469299918030690227641848674407801722752207352311094301916072132662832519915169997134139 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3350037967395429108393707836560106475082101330254350749615696357951587024937919648573902095496846539720902766966414992859853125718367914886070381 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) + (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat))) = N3.frac (-3350037967395429108393707836560106475082101330254350749615696357951587024937919648573902095496846539720902766966414992859853125718367914886070381) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-107633266863 : Int) * 68719476736 - (-6727079179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G006082E2AtanUp - q11EdgeS002G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3350037967395429108393707836560106475082101330254350749615696357951587024937919648573902095496846539720902766966414992859853125718367914886070381 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) + (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G006082E2AtanUp - q11EdgeS002G006082E2AtanDown)) = N3.frac (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G006082E2AtanSeries.lo = N3.frac (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60e0cce313dda9ce
  have hBridge53 : q11EdgeS002G006082E2AtanSeries.hi = N3.frac (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_beed0ba6af443f59
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) - (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat))) = q11EdgeS002G006082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G006082E2AtanDown * q11EdgeS002G006082E2AtanH0) + (((-q11EdgeS002G006082E2AtanDown) * q11EdgeS002G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G006082E2AtanUp - q11EdgeS002G006082E2AtanDown)) = q11EdgeS002G006082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a60459e4ee5d12d4 : q11EdgeS002G006082E2AtanShifted.lo = N3.frac (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dd8b3de7829793c : q11EdgeS002G006082E2AtanShifted.hi = N3.frac (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanShifted_exact : atanS q11EdgeS002G006082E2AtanReduced = q11EdgeS002G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082E2AtanReduced q11EdgeS002G006082E2AtanRatio q11EdgeS002G006082E2AtanIndex q11EdgeS002G006082E2AtanSeries q11EdgeS002G006082E2AtanShifted
    q11EdgeS002G006082E2AtanIndex_exact q11EdgeS002G006082E2AtanRatio_exact q11EdgeS002G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G006082E2AtanSeries.lo = N3.frac (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60e0cce313dda9ce
  have hBridge9 : q11EdgeS002G006082E2AtanSeries.hi = N3.frac (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_beed0ba6af443f59
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3350037967395829493807301339555818073740185539981138006437944789904270302495930962219968034169643491236786279244794872213282488730495995025653651 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G006082E2AtanSeries.lo) = N3.frac (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3350037967364205381800789810222679058350920028899027172600620443544448461760723244371375993949387627940162525142565746085414019745108879651274861 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G006082E2AtanSeries.hi) = N3.frac (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G006082E2AtanShifted.lo = N3.frac (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a60459e4ee5d12d4
  have hBridge21 : q11EdgeS002G006082E2AtanShifted.hi = N3.frac (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4dd8b3de7829793c
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G006082E2AtanSeries.lo) = q11EdgeS002G006082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G006082E2AtanSeries.hi) = q11EdgeS002G006082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G006082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d52c3c5a06d5a358 : q11EdgeS002G006082E2AtanPositive.lo = N3.frac (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a35ab71889120d8 : q11EdgeS002G006082E2AtanPositive.hi = N3.frac (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082E2AtanPositive_exact : atanP q11EdgeS002G006082E2AtanMagnitude = q11EdgeS002G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082E2AtanMagnitude q11EdgeS002G006082E2AtanReduced q11EdgeS002G006082E2AtanShifted q11EdgeS002G006082E2AtanPositive
    q11EdgeS002G006082E2AtanReduced_exact q11EdgeS002G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2AtanMagnitude = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (496134756821387248969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305944010846387248968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082E2AtanShifted.lo = N3.frac (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a60459e4ee5d12d4
  have hBridge24 : q11EdgeS002G006082E2AtanShifted.hi = N3.frac (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4dd8b3de7829793c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (239703726947731966981774661752934089264559139555481810281852606923022031593674349232295904995258670579538128850734692632298190314051118480690633541073381992711 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082E2AtanShifted.hi) = N3.frac (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1198518634735643924565622807152526825541730370182226376666956309352767813810464995535684821213377800340680205839028419576492169472974882727432831882430912901853 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082E2AtanShifted.lo) = N3.frac (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082E2AtanPositive.lo = N3.frac (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d52c3c5a06d5a358
  have hBridge46 : q11EdgeS002G006082E2AtanPositive.hi = N3.frac (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a35ab71889120d8
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082E2AtanShifted.hi) = q11EdgeS002G006082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082E2AtanShifted.lo) = q11EdgeS002G006082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082E2AtanValue_exact : atanI q11EdgeS002G006082E2AtanArgument = q11EdgeS002G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082E2AtanArgument q11EdgeS002G006082E2AtanMagnitude q11EdgeS002G006082E2AtanPositive q11EdgeS002G006082E2AtanValue
    q11EdgeS002G006082E2AtanMagnitude_exact q11EdgeS002G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2AtanArgument = N3.frac (496134756821387248969) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (496134756821387248969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496134756821387248969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082E2AtanPositive.lo = N3.frac (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d52c3c5a06d5a358
  have hBridge10 : q11EdgeS002G006082E2AtanPositive.hi = N3.frac (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a35ab71889120d8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1324614309004 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 373914640160730072387621540697327008162309010610053919438435201791374576029312077404219302725282534555944095817779324969664629335843548759410630434981419155456 rfl
  have hInt13 : (788867855556979375770747551280955839500567849771054258937879602152607134298708390117117615626737144005550965233394791171891716610023967673871442781747655890681 : Int) * 1099511627776 < ((1324614309004 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 280894366557182175308264277828976276836886491233150921069159318650463358632048111720346214862747061657746859897305874730656693271375394830989369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS002G006082E2AtanPositive.lo) = N3.frac (1324614309004) 1099511627776 := root129_rdn_cert (1324614309004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1324614309006 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1911556675947175967425158672549475523041808384854511447976238929157031399755784186178712323136146990020397877540431871487918262754374180452189020840021869985791 rfl
  have hInt17 : (3944339277787912789213358483184870624476301721913611551556684623571458136664138564222428730263135277312879402521319739349799639040277678037885582796854750104867 : Int) * 1099511627776 ≤ (1324614309006 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1362488357642385271054270420082040901954169124361512754561733673052158273551016759444115264804000991048056901034994127013688350281720537499810979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS002G006082E2AtanPositive.hi) = N3.frac (1324614309006) 1099511627776 := root129_rup_cert (1324614309006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082E2AtanValue.lo = N3.frac (331153577251) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G006082E2AtanValue.hi = N3.frac (662307154503) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1324614309004 : Int) * 274877906944 = (331153577251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082E2AtanPositive.lo) = q11EdgeS002G006082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1324614309006 : Int) * 549755813888 = (662307154503 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082E2AtanPositive.hi) = q11EdgeS002G006082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082E2 : EV := ⟨⟨((-607444743855 : Rat) / 1099511627776), ((-607444743793 : Rat) / 1099511627776)⟩, ⟨((-1890943446873 : Rat) / 2199023255552), ((-1890943446561 : Rat) / 2199023255552)⟩, ⟨((331153577251 : Rat) / 274877906944), ((662307154503 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082E2AtU_exact : edge q11EdgeS002G006082E2U q11EdgeS002G006082Y = q11EdgeS002G006082E2 := by
  refine q11Edge082_exact q11EdgeS002G006082E2U q11EdgeS002G006082Y q11EdgeS002G006082E2LogArgument q11EdgeS002G006082E2AtanArgument q11EdgeS002G006082E2LogValue q11EdgeS002G006082E2AtanValue q11EdgeS002G006082E2
    q11EdgeS002G006082E2LogArgument_exact q11EdgeS002G006082E2AtanArgument_exact q11EdgeS002G006082E2LogValue_exact q11EdgeS002G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082E2U = N3.frac (496134756821387248969) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (496134756821387248969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496134756821387248969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082E2LogValue.lo = N3.frac (-1890943446873) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082E2LogValue.hi = N3.frac (-1890943446561) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1890943446873 : Int) * (2199023255552 : Int) = (-1890943446873 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) = N3.frac (-1890943446873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1890943446561 : Int) * (2199023255552 : Int) = (-1890943446561 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) = N3.frac (-1890943446561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082E2AtanValue.lo = N3.frac (331153577251) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G006082E2AtanValue.hi = N3.frac (662307154503) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1890943446873 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4089966702425 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4089966702425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110436549172959486045787154022400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (496134756821387248969 : Int) * (-4089966702425 : Int) * (110436549172959486045787154022400 : Int) = (-81166985412607939255187336441993 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (-81166985412607939255187336441993) (110436549172959486045787154022400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (331153577251 : Int) * (1078481925517182480915890176 : Int) = (196819830905179624421015625 : Int) * 251103640887230281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.lo) = N3.frac (196819830905179624421015625) (1078481925517182480915890176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110436549172959486045787154022400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6496267598409381532105126707200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81166985412607939255187336441993 : Int) * 1078481925517182480915890176 + (196819830905179624421015625 : Int) * 110436549172959486045787154022400) * (6496267598409381532105126707200 : Int) = (-3588978513406914453792666849529 : Int) * 110436549172959486045787154022400 * 1078481925517182480915890176 := rfl
  have hBridge57 : ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.lo)) = N3.frac (-3588978513406914453792666849529) (6496267598409381532105126707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1890943446561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4089966702113 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4089966702113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (496134756821387248969 : Int) * (-4089966702113 : Int) * (2760913729323987151144678850560000 : Int) = (-2029174635160404437251410589371497 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2029174635160404437251410589371497) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (662307154503 : Int) * (2156963851034364961831780352 : Int) = (393639661810953594923203125 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.hi) = N3.frac (393639661810953594923203125) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2029174635160404437251410589371497 : Int) * 2156963851034364961831780352 + (393639661810953594923203125 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (-1525315868042383835749710589371497 : Int) * 2760913729323987151144678850560000 * 2156963851034364961831780352 := rfl
  have hBridge77 : ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.hi)) = N3.frac (-1525315868042383835749710589371497) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6496267598409381532105126707200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-607444743855 : Int) * 6496267598409381532105126707200 ≤ (-3588978513406914453792666849529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197619655409087049719135338496 rfl
  have hInt80 : (-3588978513406914453792666849529 : Int) * 1099511627776 < ((-607444743855 : Int)+1) * 6496267598409381532105126707200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6298647943000294482385991368703 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.lo))) = N3.frac (-607444743855) 1099511627776 := root129_rdn_cert (-607444743855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-607444743793 : Int)-1) * 2760913729323987151144678850560000 < (-1525315868042383835749710589371497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2702570041072486764070622176739327 rfl
  have hInt84 : (-1525315868042383835749710589371497 : Int) * 1099511627776 ≤ (-607444743793 : Int) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58343688251500387074056673820672 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.hi))) = N3.frac (-607444743793) 1099511627776 := root129_rup_cert (-607444743793 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082E2.g.lo = N3.frac (-607444743855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-607444743855 : Int) * 1099511627776 = (-607444743855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.lo))) = q11EdgeS002G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082E2.g.hi = N3.frac (-607444743793) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-607444743793 : Int) * 1099511627776 = (-607444743793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082E2AtanValue.hi))) = q11EdgeS002G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082E2.l.lo = N3.frac (-1890943446873) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1890943446873 : Int) * 2199023255552 = (-1890943446873 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.lo) = q11EdgeS002G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082E2.l.hi = N3.frac (-1890943446561) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1890943446561 : Int) * 2199023255552 = (-1890943446561 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082E2LogValue.hi) = q11EdgeS002G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082E2.a.lo = N3.frac (331153577251) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (331153577251 : Int) * 274877906944 = (331153577251 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G006082E2AtanValue.lo = q11EdgeS002G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082E2.a.hi = N3.frac (662307154503) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (662307154503 : Int) * 549755813888 = (662307154503 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082E2AtanValue.hi = q11EdgeS002G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082E2_exact : edge (q11EdgeS002G006082X - 2) q11EdgeS002G006082Y = q11EdgeS002G006082E2 := by
  rw [q11EdgeS002G006082E2U_exact]
  exact q11EdgeS002G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
