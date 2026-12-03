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
def q11EdgeS002G006082F02U : Rat := ((6145966676784068571469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082F02LogArgument : Rat := ((37809078911994734579210185258853438360817961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082F02AtanArgument : Rat := ((6145966676784068571469 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082F02U_exact : q11EdgeS002G006082X + frequencyEdge 2 = q11EdgeS002G006082F02U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 2 + (5 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (6145966676784068571469 : Int) * 1255518204436151405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G006082X + frequencyEdge 2) = N3.frac (6145966676784068571469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082F02U = N3.frac (6145966676784068571469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6145966676784068571469 : Int) * 1255518204436151405000 = (6145966676784068571469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X + frequencyEdge 2) = q11EdgeS002G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082F02LogArgument_exact : q11EdgeS002G006082F02U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082F02LogArgument := by
  have hBridge1 : q11EdgeS002G006082F02U = N3.frac (6145966676784068571469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6145966676784068571469 : Int) * (6145966676784068571469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (37772906392140207600509560258853438360817961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082F02U * q11EdgeS002G006082F02U) = N3.frac (37772906392140207600509560258853438360817961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02U ^ 2) = (q11EdgeS002G006082F02U * q11EdgeS002G006082F02U) := pow_two q11EdgeS002G006082F02U
  have hBridge8 : (q11EdgeS002G006082F02U ^ 2) = N3.frac (37772906392140207600509560258853438360817961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37772906392140207600509560258853438360817961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082F02U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082F02LogArgument = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 = (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082F02U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082F02AtanArgument_exact : q11EdgeS002G006082F02U / q11EdgeS002G006082Y = q11EdgeS002G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G006082F02U = N3.frac (6145966676784068571469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6145966676784068571469 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (6145966676784068571469 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082F02U / q11EdgeS002G006082Y) = N3.frac (6145966676784068571469) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082F02AtanArgument = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6145966676784068571469 : Int) * 190190745975000000000 = (6145966676784068571469 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082F02U / q11EdgeS002G006082Y) = q11EdgeS002G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082F02LogK : Int := 5
def q11EdgeS002G006082F02LogDown : Rat := ((824137958099 : Rat) / 1099511627776)
def q11EdgeS002G006082F02LogUp : Rat := ((206034489525 : Rat) / 274877906944)
def q11EdgeS002G006082F02LogY : Rat := ((-275373669677 : Rat) / 1923649585875)
theorem q11EdgeS002G006082F02LogK_exact : logRed q11EdgeS002G006082F02LogArgument = q11EdgeS002G006082F02LogK := by
  have hBridge1 : q11EdgeS002G006082F02LogArgument = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-603714575871467884074116408334231115632359 : Int) * 37809078911994734579210185258853438360817961 + (14480439068106867552087076973731770005322600 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082F02LogArgument.num = (37809078911994734579210185258853438360817961 : Int) ∧ q11EdgeS002G006082F02LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-603714575871467884074116408334231115632359) (14480439068106867552087076973731770005322600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37809078911994734579210185258853438360817961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37809078911994734579210185258853438360817961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37809078911994734579210185258853438360817961 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37809078911994734579210185258853438360817961 : Int) * 1 * (25221215386729242776729300609335584400000000 : Int) = (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (37809078911994734579210185258853438360817961) (25221215386729242776729300609335584400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25221215386729242776729300609335584400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25221215386729242776729300609335584399999999 rfl
  have hInt41 : (4 : Int) * 25221215386729242776729300609335584400000000 < (37809078911994734579210185258853438360817961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12542375189067232630713353339217977482453882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37809078911994734579210185258853438360817961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G006082F02LogDown_exact : rdn (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK) = q11EdgeS002G006082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogArgument = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37809078911994734579210185258853438360817961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK) = N3.frac (37809078911994734579210185258853438360817961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50442430773458485553458601218671168800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824137958099 : Int) * 50442430773458485553458601218671168800000000 ≤ (37809078911994734579210185258853438360817961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50328139956203686716093878563681406727284736 rfl
  have hInt18 : (37809078911994734579210185258853438360817961 : Int) * 1099511627776 < ((824137958099 : Int)+1) * 50442430773458485553458601218671168800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114290817254798837364722654989762072715263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK)) = N3.frac (824137958099) 1099511627776 := root129_rdn_cert (824137958099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F02LogDown = N3.frac (824137958099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824137958099 : Int) * 1099511627776 = (824137958099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK)) = q11EdgeS002G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F02LogUp_exact : rup (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK) = q11EdgeS002G006082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogArgument = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50442430773458485553458601218671168800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37809078911994734579210185258853438360817961 : Int) * 1 * (50442430773458485553458601218671168800000000 : Int) = (37809078911994734579210185258853438360817961 : Int) * 1576325961670577673545581288083474025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK) = N3.frac (37809078911994734579210185258853438360817961) (50442430773458485553458601218671168800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50442430773458485553458601218671168800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824137958100 : Int)-1) * 50442430773458485553458601218671168800000000 < (37809078911994734579210185258853438360817961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50328139956203686716093878563681406727284735 rfl
  have hInt18 : (37809078911994734579210185258853438360817961 : Int) * 1099511627776 ≤ (824137958100 : Int) * 50442430773458485553458601218671168800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114290817254798837364722654989762072715264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK)) = N3.frac (824137958100) 1099511627776 := root129_rup_cert (824137958100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082F02LogUp = N3.frac (206034489525) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824137958100 : Int) * 274877906944 = (206034489525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082F02LogArgument / pow2z q11EdgeS002G006082F02LogK)) = q11EdgeS002G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082F02LogY_exact : logCoordinate q11EdgeS002G006082F02LogDown = q11EdgeS002G006082F02LogY := by
  have hBridge1 : q11EdgeS002G006082F02LogDown = N3.frac (824137958099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824137958099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275373669677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082F02LogDown - (1 : Rat)) = N3.frac (-275373669677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824137958099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923649585875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082F02LogDown + (1 : Rat)) = N3.frac (1923649585875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275373669677 : Int) * 1099511627776 * (1923649585875 : Int) = (-275373669677 : Int) * 1099511627776 * (1923649585875 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082F02LogDown - (1 : Rat)) / (q11EdgeS002G006082F02LogDown + (1 : Rat))) = N3.frac (-275373669677) (1923649585875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082F02LogDown = ((q11EdgeS002G006082F02LogDown - (1 : Rat)) / (q11EdgeS002G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082F02LogDown = N3.frac (-275373669677) (1923649585875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt23 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275373669677 : Int) * 1923649585875 = (-275373669677 : Int) * 1923649585875 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082F02LogDown = q11EdgeS002G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082F02LogH0 : Rat := ((53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668 : Rat) / 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125)
def q11EdgeS002G006082F02LogH1 : Rat := ((4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567 : Rat) / 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125)
def q11EdgeS002G006082F02LogH2 : Rat := ((791933841712234924648546053825276570034421098471138756922941857349028743648 : Rat) / 3901633803037339582076223900652908570965386000443752866316688892364501953125)
def q11EdgeS002G006082F02LogH3 : Rat := ((153065810298117803137197690127118314687104725611687 : Rat) / 1054373734206603336024686079722260130236815673828125)
def q11EdgeS002G006082F02LogH4 : Rat := ((4598575660352227397581204 : Rat) / 40704705021607648994671875)
def q11EdgeS002G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F02LogP1 : Rat := ((75830657951377509284329 : Rat) / 3700427729237058999515625)
def q11EdgeS002G006082F02LogP2 : Rat := ((5750288685338813073227700920359512593764980241 : Rat) / 13693165379306536831489429606782599093984619140625)
def q11EdgeS002G006082F02LogP3 : Rat := ((436048174419603790066544305628070589891372006162204026389402735943289 : Rat) / 50670568870614799767223687021466345077472545460308478783333621978759765625)
def q11EdgeS002G006082F02LogP4 : Rat := ((33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081 : Rat) / 187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625)
def q11EdgeS002G006082F02LogP5 : Rat := ((2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649 : Rat) / 693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625)
def q11EdgeS002G006082F02LogP6 : Rat := ((190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521 : Rat) / 2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625)
theorem q11EdgeS002G006082F02LogH6_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 6 0 = q11EdgeS002G006082F02LogH6 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082F02LogH5_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 5 1 = q11EdgeS002G006082F02LogH5 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3700427729237058999515625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH6)) = q11EdgeS002G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 5 0 q11EdgeS002G006082F02LogH6 q11EdgeS002G006082F02LogH5 q11EdgeS002G006082F02LogH6_exact hBridge32
theorem q11EdgeS002G006082F02LogH4_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 4 2 = q11EdgeS002G006082F02LogH4 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH4 = N3.frac (4598575660352227397581204) (40704705021607648994671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (1 : Int) * (40704705021607648994671875 : Int) = (75830657951377509284329 : Int) * 3700427729237058999515625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH5) = N3.frac (75830657951377509284329) (40704705021607648994671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40704705021607648994671875 + (75830657951377509284329 : Int) * 9) * (40704705021607648994671875 : Int) = (4598575660352227397581204 : Int) * 9 * 40704705021607648994671875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH5)) = N3.frac (4598575660352227397581204) (40704705021607648994671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4598575660352227397581204 : Int) * 40704705021607648994671875 = (4598575660352227397581204 : Int) * 40704705021607648994671875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH5)) = q11EdgeS002G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 4 1 q11EdgeS002G006082F02LogH5 q11EdgeS002G006082F02LogH4 q11EdgeS002G006082F02LogH5_exact hBridge32
theorem q11EdgeS002G006082F02LogH3_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 3 3 = q11EdgeS002G006082F02LogH3 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH3 = N3.frac (153065810298117803137197690127118314687104725611687) (1054373734206603336024686079722260130236815673828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH4 = N3.frac (4598575660352227397581204) (40704705021607648994671875) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40704705021607648994671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150624819172371905146383725674608590033830810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (4598575660352227397581204 : Int) * (150624819172371905146383725674608590033830810546875 : Int) = (348713017963699712973423493215674950467702152116 : Int) * 3700427729237058999515625 * 40704705021607648994671875 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH4) = N3.frac (348713017963699712973423493215674950467702152116) (150624819172371905146383725674608590033830810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150624819172371905146383725674608590033830810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1054373734206603336024686079722260130236815673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150624819172371905146383725674608590033830810546875 + (348713017963699712973423493215674950467702152116 : Int) * 7) * (1054373734206603336024686079722260130236815673828125 : Int) = (153065810298117803137197690127118314687104725611687 : Int) * 7 * 150624819172371905146383725674608590033830810546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH4)) = N3.frac (153065810298117803137197690127118314687104725611687) (1054373734206603336024686079722260130236815673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1054373734206603336024686079722260130236815673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1054373734206603336024686079722260130236815673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153065810298117803137197690127118314687104725611687 : Int) * 1054373734206603336024686079722260130236815673828125 = (153065810298117803137197690127118314687104725611687 : Int) * 1054373734206603336024686079722260130236815673828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH4)) = q11EdgeS002G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 3 2 q11EdgeS002G006082F02LogH4 q11EdgeS002G006082F02LogH3 q11EdgeS002G006082F02LogH4_exact hBridge32
theorem q11EdgeS002G006082F02LogH2_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 2 4 = q11EdgeS002G006082F02LogH2 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH2 = N3.frac (791933841712234924648546053825276570034421098471138756922941857349028743648) (3901633803037339582076223900652908570965386000443752866316688892364501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH3 = N3.frac (153065810298117803137197690127118314687104725611687) (1054373734206603336024686079722260130236815673828125) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1054373734206603336024686079722260130236815673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (153065810298117803137197690127118314687104725611687 : Int) * (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) = (11607081104767008233301273694694855841343898382388183659604078876128353023 : Int) * 3700427729237058999515625 * 1054373734206603336024686079722260130236815673828125 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH3) = N3.frac (11607081104767008233301273694694855841343898382388183659604078876128353023) (3901633803037339582076223900652908570965386000443752866316688892364501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3901633803037339582076223900652908570965386000443752866316688892364501953125 + (11607081104767008233301273694694855841343898382388183659604078876128353023 : Int) * 5) * (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) = (791933841712234924648546053825276570034421098471138756922941857349028743648 : Int) * 5 * 3901633803037339582076223900652908570965386000443752866316688892364501953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH3)) = N3.frac (791933841712234924648546053825276570034421098471138756922941857349028743648) (3901633803037339582076223900652908570965386000443752866316688892364501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (791933841712234924648546053825276570034421098471138756922941857349028743648 : Int) * 3901633803037339582076223900652908570965386000443752866316688892364501953125 = (791933841712234924648546053825276570034421098471138756922941857349028743648 : Int) * 3901633803037339582076223900652908570965386000443752866316688892364501953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH3)) = q11EdgeS002G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 2 3 q11EdgeS002G006082F02LogH3 q11EdgeS002G006082F02LogH2 q11EdgeS002G006082F02LogH3_exact hBridge32
theorem q11EdgeS002G006082F02LogH1_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 1 5 = q11EdgeS002G006082F02LogH1 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH1 = N3.frac (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567) (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH2 = N3.frac (791933841712234924648546053825276570034421098471138756922941857349028743648) (3901633803037339582076223900652908570965386000443752866316688892364501953125) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3901633803037339582076223900652908570965386000443752866316688892364501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (791933841712234924648546053825276570034421098471138756922941857349028743648 : Int) * (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) = (60052864271000825120600856071462574562884659885226798277462594877482468756407861795425806484692192 : Int) * 3700427729237058999515625 * 3901633803037339582076223900652908570965386000443752866316688892364501953125 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH2) = N3.frac (60052864271000825120600856071462574562884659885226798277462594877482468756407861795425806484692192) (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 + (60052864271000825120600856071462574562884659885226798277462594877482468756407861795425806484692192 : Int) * 3) * (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) = (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567 : Int) * 3 * 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH2)) = N3.frac (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567) (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567 : Int) * 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 = (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567 : Int) * 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH2)) = q11EdgeS002G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 1 4 q11EdgeS002G006082F02LogH2 q11EdgeS002G006082F02LogH1 q11EdgeS002G006082F02LogH2_exact hBridge32
theorem q11EdgeS002G006082F02LogH0_exact : hsum (q11EdgeS002G006082F02LogY ^ 2) 0 6 = q11EdgeS002G006082F02LogH0 := by
  have hBridge1 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt2 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge6 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge8 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082F02LogH0 = N3.frac (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668) (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082F02LogH1 = N3.frac (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567) (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125) := rfl
  have hInt19 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75830657951377509284329 : Int) * (4872624168967005231030102564148049335262479845310626885663910074725190655466840691592693720303051567 : Int) * (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) = (369494296682552063541902361442339338188609029871937861661933351804014111720300804342467204355880180652208456711052951993543 : Int) * 3700427729237058999515625 * 14437713914088013217728505124229760282098785556276200262159342439543124560131298489391803741455078125 := rfl
  have hBridge23 : ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH1) = N3.frac (369494296682552063541902361442339338188609029871937861661933351804014111720300804342467204355880180652208456711052951993543) (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 + (369494296682552063541902361442339338188609029871937861661933351804014111720300804342467204355880180652208456711052951993543 : Int) * 1) * (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) = (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668 : Int) * 1 * 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH1)) = N3.frac (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668) (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668 : Int) * 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 = (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668 : Int) * 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082F02LogY ^ 2) * q11EdgeS002G006082F02LogH1)) = q11EdgeS002G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 0 5 q11EdgeS002G006082F02LogH1 q11EdgeS002G006082F02LogH0 q11EdgeS002G006082F02LogH1_exact hBridge32
theorem q11EdgeS002G006082F02LogP0_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F02LogP0 := by
  have hBridge1 : q11EdgeS002G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082F02LogP1_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F02LogP1 := by
  have hBridge1 : q11EdgeS002G006082F02LogP1 = N3.frac (75830657951377509284329) (3700427729237058999515625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75830657951377509284329 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP0 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75830657951377509284329 : Int) * 3700427729237058999515625 = (75830657951377509284329 : Int) * 3700427729237058999515625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP0 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 0 q11EdgeS002G006082F02LogP0 q11EdgeS002G006082F02LogP1 q11EdgeS002G006082F02LogP0_exact hBridge19
theorem q11EdgeS002G006082F02LogP2_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F02LogP2 := by
  have hBridge1 : q11EdgeS002G006082F02LogP2 = N3.frac (5750288685338813073227700920359512593764980241) (13693165379306536831489429606782599093984619140625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP1 = N3.frac (75830657951377509284329) (3700427729237058999515625) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13693165379306536831489429606782599093984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75830657951377509284329 : Int) * (75830657951377509284329 : Int) * (13693165379306536831489429606782599093984619140625 : Int) = (5750288685338813073227700920359512593764980241 : Int) * 3700427729237058999515625 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP1 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (5750288685338813073227700920359512593764980241) (13693165379306536831489429606782599093984619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13693165379306536831489429606782599093984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13693165379306536831489429606782599093984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5750288685338813073227700920359512593764980241 : Int) * 13693165379306536831489429606782599093984619140625 = (5750288685338813073227700920359512593764980241 : Int) * 13693165379306536831489429606782599093984619140625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP1 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 1 q11EdgeS002G006082F02LogP1 q11EdgeS002G006082F02LogP2 q11EdgeS002G006082F02LogP1_exact hBridge19
theorem q11EdgeS002G006082F02LogP3_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F02LogP3 := by
  have hBridge1 : q11EdgeS002G006082F02LogP3 = N3.frac (436048174419603790066544305628070589891372006162204026389402735943289) (50670568870614799767223687021466345077472545460308478783333621978759765625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP2 = N3.frac (5750288685338813073227700920359512593764980241) (13693165379306536831489429606782599093984619140625) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (13693165379306536831489429606782599093984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50670568870614799767223687021466345077472545460308478783333621978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5750288685338813073227700920359512593764980241 : Int) * (75830657951377509284329 : Int) * (50670568870614799767223687021466345077472545460308478783333621978759765625 : Int) = (436048174419603790066544305628070589891372006162204026389402735943289 : Int) * 13693165379306536831489429606782599093984619140625 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP2 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (436048174419603790066544305628070589891372006162204026389402735943289) (50670568870614799767223687021466345077472545460308478783333621978759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50670568870614799767223687021466345077472545460308478783333621978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50670568870614799767223687021466345077472545460308478783333621978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436048174419603790066544305628070589891372006162204026389402735943289 : Int) * 50670568870614799767223687021466345077472545460308478783333621978759765625 = (436048174419603790066544305628070589891372006162204026389402735943289 : Int) * 50670568870614799767223687021466345077472545460308478783333621978759765625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP2 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 2 q11EdgeS002G006082F02LogP2 q11EdgeS002G006082F02LogP3 q11EdgeS002G006082F02LogP2_exact hBridge19
theorem q11EdgeS002G006082F02LogP4_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F02LogP4 := by
  have hBridge1 : q11EdgeS002G006082F02LogP4 = N3.frac (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081) (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP3 = N3.frac (436048174419603790066544305628070589891372006162204026389402735943289) (50670568870614799767223687021466345077472545460308478783333621978759765625) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (50670568870614799767223687021466345077472545460308478783333621978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436048174419603790066544305628070589891372006162204026389402735943289 : Int) * (75830657951377509284329 : Int) * (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 : Int) = (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081 : Int) * 50670568870614799767223687021466345077472545460308478783333621978759765625 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP3 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081) (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081 : Int) * 187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 = (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081 : Int) * 187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP3 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 3 q11EdgeS002G006082F02LogP3 q11EdgeS002G006082F02LogP4 q11EdgeS002G006082F02LogP3_exact hBridge19
theorem q11EdgeS002G006082F02LogP5_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F02LogP5 := by
  have hBridge1 : q11EdgeS002G006082F02LogP5 = N3.frac (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649) (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP4 = N3.frac (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081) (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33065819964735575187737444360404782226239252020625742457307975020390667149656544595120418081 : Int) * (75830657951377509284329 : Int) * (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 : Int) = (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649 : Int) * 187502778105039132697772793821165717949334877354236367041030421292767851430276603758335113525390625 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP4 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649) (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649 : Int) * 693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 = (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649 : Int) * 693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP4 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 4 q11EdgeS002G006082F02LogP4 q11EdgeS002G006082F02LogP5 q11EdgeS002G006082F02LogP4_exact hBridge19
theorem q11EdgeS002G006082F02LogP6_exact : (q11EdgeS002G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F02LogP6 := by
  have hBridge1 : q11EdgeS002G006082F02LogP6 = N3.frac (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521) (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625) := rfl
  have hBridge2 : q11EdgeS002G006082F02LogP5 = N3.frac (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649) (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625) := rfl
  have hBridge3 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hInt4 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge8 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge10 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge9.trans hBridge8
  have hInt11 : (693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2507402883627692938253199639895597941339844883549132952660973965217509534504189450258811899644681794126333581552649 : Int) * (75830657951377509284329 : Int) * (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 : Int) = (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521 : Int) * 693840479408870102248929836411214480633879824192654640277859489400231574948090998465814382337525348038412630558013916015625 * 3700427729237058999515625 := rfl
  have hBridge15 : (q11EdgeS002G006082F02LogP5 * (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521) (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521 : Int) * 2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 = (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521 : Int) * 2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 := rfl
  have hBridge19 : (q11EdgeS002G006082F02LogP5 * (q11EdgeS002G006082F02LogY ^ 2)) = q11EdgeS002G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02LogY ^ 2) 5 q11EdgeS002G006082F02LogP5 q11EdgeS002G006082F02LogP6 q11EdgeS002G006082F02LogP5_exact hBridge19
def q11EdgeS002G006082F02LogPositive : QI := ⟨((3493645924387 : Rat) / 1099511627776), ((3493645924437 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082F02LogPositive_exact : logPos q11EdgeS002G006082F02LogArgument q11EdgeS002G006082F02LogK = q11EdgeS002G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082F02LogArgument q11EdgeS002G006082F02LogK q11EdgeS002G006082F02LogDown q11EdgeS002G006082F02LogUp q11EdgeS002G006082F02LogY q11EdgeS002G006082F02LogH0 q11EdgeS002G006082F02LogP6 q11EdgeS002G006082F02LogPositive
    q11EdgeS002G006082F02LogDown_exact q11EdgeS002G006082F02LogUp_exact q11EdgeS002G006082F02LogY_exact q11EdgeS002G006082F02LogH0_exact q11EdgeS002G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02LogDown = N3.frac (824137958099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F02LogUp = N3.frac (206034489525) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082F02LogY = N3.frac (-275373669677) (1923649585875) := rfl
  have hBridge7 : q11EdgeS002G006082F02LogH0 = N3.frac (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668) (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125) := rfl
  have hBridge8 : q11EdgeS002G006082F02LogP6 = N3.frac (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521) (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824137958099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824137958098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923649585875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923649585874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275373669677 : Int) * 1 < (0 : Int) * 1923649585875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275373669676 rfl
  have hBridge16 : q11EdgeS002G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082F02LogY) = N3.frac (275373669677) (1923649585875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275373669677) (1923649585875))
  have hInt18 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275373669677 : Int) * (53795211211165549936709499765105854346997355492706345163057114035621845382723307686210174644345331979609981009678124485196668 : Int) * (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) = (-14813784722267949242433490044624168625888924308241058675693636423930250461707215773471275800508432404470023409851346792079432930213036236 : Int) * 1923649585875 * 53425716914482997873167597403663515008808746462834407301395180683817831271003006881867707439989451798957772552967071533203125 := rfl
  have hBridge22 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0) = N3.frac (-14813784722267949242433490044624168625888924308241058675693636423930250461707215773471275800508432404470023409851346792079432930213036236) (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14813784722267949242433490044624168625888924308241058675693636423930250461707215773471275800508432404470023409851346792079432930213036236 : Int) * (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) = (-29627569444535898484866980089248337251777848616482117351387272847860500923414431546942551601016864808940046819702693584158865860426072472 : Int) * 1 * 102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) = N3.frac (-29627569444535898484866980089248337251777848616482117351387272847860500923414431546942551601016864808940046819702693584158865860426072472) (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4938982911007349649187228140695030676935949547700468679785156571595501352219264359268848032861992521459986339593378379153007335904198043863289058208465576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275373669677 : Int) * (190138010414669209100059306556644793423812887706924458401217497549392651744845785942269104076823839590691695497935257723146858880624137521 : Int) * (4938982911007349649187228140695030676935949547700468679785156571595501352219264359268848032861992521459986339593378379153007335904198043863289058208465576171875 : Int) = (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 1923649585875 * 2567506549671717584793113582586849513016923102349049172190962495868710500272398973085578333858612549402390435296606657323442050255835056304931640625 := rfl
  have hBridge32 : ((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) = N3.frac (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717) (4938982911007349649187228140695030676935949547700468679785156571595501352219264359268848032861992521459986339593378379153007335904198043863289058208465576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923649585875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275373669677 : Int) * (-275373669677 : Int) * (3700427729237058999515625 : Int) = (75830657951377509284329 : Int) * 1923649585875 * 1923649585875 := rfl
  have hBridge37 : (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) = N3.frac (75830657951377509284329) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082F02LogY ^ 2) = (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogY) := pow_two q11EdgeS002G006082F02LogY
  have hBridge39 : (q11EdgeS002G006082F02LogY ^ 2) = N3.frac (75830657951377509284329) (3700427729237058999515625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3700427729237058999515625 - (75830657951377509284329 : Int) * 1) * (3700427729237058999515625 : Int) = (3624597071285681490231296 : Int) * 1 * 3700427729237058999515625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2)) = N3.frac (3624597071285681490231296) (3700427729237058999515625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4938982911007349649187228140695030676935949547700468679785156571595501352219264359268848032861992521459986339593378379153007335904198043863289058208465576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3700427729237058999515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4837771280580637973189428204133981756290940605970333599500948884673792505421244118786176987470223179685061870925000889212434944000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3624597071285681490231296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 3700427729237058999515625 * (4837771280580637973189428204133981756290940605970333599500948884673792505421244118786176987470223179685061870925000889212434944000000000000000000000000000000000 : Int) = (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 4938982911007349649187228140695030676935949547700468679785156571595501352219264359268848032861992521459986339593378379153007335904198043863289058208465576171875 * (3624597071285681490231296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))) = N3.frac (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717) (4837771280580637973189428204133981756290940605970333599500948884673792505421244118786176987470223179685061870925000889212434944000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4837771280580637973189428204133981756290940605970333599500948884673792505421244118786176987470223179685061870925000889212434944000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * (2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 : Int) = (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 1 * 4837771280580637973189428204133981756290940605970333599500948884673792505421244118786176987470223179685061870925000889212434944000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2)))) = N3.frac (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717) (2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G006082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206034489525 : Int) * 1099511627776 - (824137958099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824137958099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824137958099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824137958099 : Int) = (1 : Int) * 1099511627776 * (824137958099 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) / q11EdgeS002G006082F02LogDown) = N3.frac (1) (824137958099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29627569444535898484866980089248337251777848616482117351387272847860500923414431546942551601016864808940046819702693584158865860426072472 : Int) * 2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 - (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375) * (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Int) = (-10738800144604124905108597010161291467849200491040715583926521097610884293725959317807178886811497307146475557950656227028304684687913526509357225278238698869413 : Int) * 102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 * 2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) = N3.frac (-10738800144604124905108597010161291467849200491040715583926521097610884293725959317807178886811497307146475557950656227028304684687913526509357225278238698869413) (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10738800144604124905108597010161291467849200491040715583926521097610884293725959317807178886811497307146475557950656227028304684687913526509357225278238698869413 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000) * (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Int) = (118362769503537169541848325614591503554623238563575365714511840890184720695762098545799166022979372100067133955678801530616434604519511746730070879169761301130587 : Int) * 37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogK : Rat) * L2.lo)) = N3.frac (118362769503537169541848325614591503554623238563575365714511840890184720695762098545799166022979372100067133955678801530616434604519511746730070879169761301130587) (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29627569444535898484866980089248337251777848616482117351387272847860500923414431546942551601016864808940046819702693584158865860426072472 : Int) * 2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 + (52359001672971104581942573924839183633710952005262109793368994704799009073556261145371862457894022034765969839995491695785706234353125221300875650717 : Int) * 102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375) * (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) = (-17898000238319112755968478315062433651606922725204030436940746859958532094696916397236076739223406572405566132133107259927405900762856290818801614103619548045549 : Int) * 102772358217620201648447354520026045854541792110309278684029915632146970438405559084184590463471365367433392928127548657357692718505859375 * 2418885640290318986594714102066990878145470302985166799750474442336896252710622059393088493735111589842530935462500444606217472000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) = N3.frac (-17898000238319112755968478315062433651606922725204030436940746859958532094696916397236076739223406572405566132133107259927405900762856290818801614103619548045549) (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824137958099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17898000238319112755968478315062433651606922725204030436940746859958532094696916397236076739223406572405566132133107259927405900762856290818801614103619548045549 : Int) * 824137958099 + (1 : Int) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000) * (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) = (-17898000238243779820718989143089483178759352865959067728430195960520749326888795154902477906813607143820134580664632645128963148762856290818801614103619548045549 : Int) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 * 824137958099 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) / q11EdgeS002G006082F02LogDown)) = N3.frac (-17898000238243779820718989143089483178759352865959067728430195960520749326888795154902477906813607143820134580664632645128963148762856290818801614103619548045549) (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17898000238243779820718989143089483178759352865959067728430195960520749326888795154902477906813607143820134580664632645128963148762856290818801614103619548045549 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000) * (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Int) = (197271282508658377591186305555335766128641033868166331598329076041355022061559278837874665295269038365824660965413802938308727136633873388304709802216380451954451 : Int) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) / q11EdgeS002G006082F02LogDown)) + ((q11EdgeS002G006082F02LogK : Rat) * L2.hi)) = N3.frac (197271282508658377591186305555335766128641033868166331598329076041355022061559278837874665295269038365824660965413802938308727136633873388304709802216380451954451) (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493645924387 : Int) * 37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 ≤ (118362769503537169541848325614591503554623238563575365714511840890184720695762098545799166022979372100067133955678801530616434604519511746730070879169761301130587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28562229358020687364797676921448680319687962397531900178793859444449826764095410540221854359518691697860350316334538848652706174333277643799659643463421512384512 rfl
  have hInt115 : (118362769503537169541848325614591503554623238563575365714511840890184720695762098545799166022979372100067133955678801530616434604519511746730070879169761301130587 : Int) * 1099511627776 < ((3493645924387 : Int)+1) * 37250838860470912393558597171831659523440242665971568716157306411988202291743579714653562803520718483574976406122506846935749068800000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8688609502450225028760920250382979203752280268439668537363446967538375527648169174431708444002026785714626089787967998283042894466722356200340356536578487615487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogK : Rat) * L2.lo))) = N3.frac (3493645924387) 1099511627776 := root129_rdn_cert (3493645924387 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493645924437 : Int)-1) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 < (197271282508658377591186305555335766128641033868166331598329076041355022061559278837874665295269038365824660965413802938308727136633873388304709802216380451954451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43506980047172245161684399765165963571091798243235451096620485843646747633736978760562108748383732544200766904012600153763415186799995722235483299344979618430975 rfl
  have hInt119 : (197271282508658377591186305555335766128641033868166331598329076041355022061559278837874665295269038365824660965413802938308727136633873388304709802216380451954451 : Int) * 1099511627776 ≤ (3493645924437 : Int) * 62084731434118187322597661953052765872400404443285947860262177353313670486239299524422604672534530805958294010204178078226248448000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18577751386945942160913262187886802301308606200050496763641691509666922852502320763860495924150798261757527106191577924462833261200004277764516700655020381569024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) / q11EdgeS002G006082F02LogDown)) + ((q11EdgeS002G006082F02LogK : Rat) * L2.hi))) = N3.frac (3493645924437) 1099511627776 := root129_rup_cert (3493645924437 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082F02LogPositive.lo = N3.frac (3493645924387) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082F02LogPositive.hi = N3.frac (3493645924437) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493645924387 : Int) * 1099511627776 = (3493645924387 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogK : Rat) * L2.lo))) = q11EdgeS002G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493645924437 : Int) * 1099511627776 = (3493645924437 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082F02LogY * q11EdgeS002G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082F02LogY) * q11EdgeS002G006082F02LogP6) / ((1 : Rat) - (q11EdgeS002G006082F02LogY ^ 2))))) + ((q11EdgeS002G006082F02LogUp - q11EdgeS002G006082F02LogDown) / q11EdgeS002G006082F02LogDown)) + ((q11EdgeS002G006082F02LogK : Rat) * L2.hi))) = q11EdgeS002G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082F02LogValue : QI := ⟨((3493645924387 : Rat) / 1099511627776), ((3493645924437 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082F02LogValue_exact : logI q11EdgeS002G006082F02LogArgument = q11EdgeS002G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082F02LogArgument q11EdgeS002G006082F02LogK q11EdgeS002G006082F02LogPositive q11EdgeS002G006082F02LogValue q11EdgeS002G006082F02LogK_exact q11EdgeS002G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02LogArgument = N3.frac (37809078911994734579210185258853438360817961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (37809078911994734579210185258853438360817961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37809078911994734579210185258853438360817960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F02LogPositive.lo = N3.frac (3493645924387) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082F02LogPositive.hi = N3.frac (3493645924437) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082F02LogValue.lo = N3.frac (3493645924387) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082F02LogValue.hi = N3.frac (3493645924437) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3493645924387 : Int) * 1099511627776 = (3493645924387 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082F02LogPositive.lo = q11EdgeS002G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3493645924437 : Int) * 1099511627776 = (3493645924437 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082F02LogPositive.hi = q11EdgeS002G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082F02AtanMagnitude : Rat := ((6145966676784068571469 : Rat) / 190190745975000000000)
def q11EdgeS002G006082F02AtanReduced : Rat := ((190190745975000000000 : Rat) / 6145966676784068571469)
def q11EdgeS002G006082F02AtanRatio : Rat := ((190190745975000000000 : Rat) / 6145966676784068571469)
def q11EdgeS002G006082F02AtanDown : Rat := ((34025068421 : Rat) / 1099511627776)
def q11EdgeS002G006082F02AtanUp : Rat := ((17012534211 : Rat) / 549755813888)
def q11EdgeS002G006082F02AtanIndex : Nat := 0
theorem q11EdgeS002G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082F02AtanArgument = q11EdgeS002G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082F02AtanArgument = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (6145966676784068571469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145966676784068571469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082F02AtanMagnitude = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6145966676784068571469 : Int) * 190190745975000000000 = (6145966676784068571469 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082F02AtanArgument = q11EdgeS002G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082F02AtanMagnitude = q11EdgeS002G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G006082F02AtanMagnitude = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (6145966676784068571469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5955775930809068571468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (6145966676784068571469 : Int) = (190190745975000000000 : Int) * 1 * (6145966676784068571469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082F02AtanMagnitude) = N3.frac (190190745975000000000) (6145966676784068571469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082F02AtanReduced = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hInt14 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 6145966676784068571469 = (190190745975000000000 : Int) * 6145966676784068571469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082F02AtanMagnitude) = q11EdgeS002G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082F02AtanIndex_exact : atIdx q11EdgeS002G006082F02AtanReduced = q11EdgeS002G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G006082F02AtanReduced = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6145966676784068571469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145966676784068571468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 6145966676784068571469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4624440708984068571468 rfl
  have hBridge13 : q11EdgeS002G006082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082F02AtanIndex]
theorem q11EdgeS002G006082F02AtanRatio_exact : (q11EdgeS002G006082F02AtanReduced - (q11EdgeS002G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082F02AtanReduced * ((q11EdgeS002G006082F02AtanIndex : Rat) / 4)) = q11EdgeS002G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G006082F02AtanReduced = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 6145966676784068571469) * (6145966676784068571469 : Int) = (190190745975000000000 : Int) * 6145966676784068571469 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082F02AtanReduced - ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (6145966676784068571469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6145966676784068571469 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082F02AtanReduced * ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082F02AtanReduced * ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (6145966676784068571469 : Int) = (190190745975000000000 : Int) * 6145966676784068571469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F02AtanReduced - ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F02AtanReduced * ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (6145966676784068571469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082F02AtanRatio = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hInt35 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6145966676784068571469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 6145966676784068571469 = (190190745975000000000 : Int) * 6145966676784068571469 := rfl
  have hBridge38 : ((q11EdgeS002G006082F02AtanReduced - ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082F02AtanReduced * ((q11EdgeS002G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082F02AtanDown_exact : rdn q11EdgeS002G006082F02AtanRatio = q11EdgeS002G006082F02AtanDown := by
  have hBridge1 : q11EdgeS002G006082F02AtanRatio = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hInt2 : 0 < (6145966676784068571469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34025068421 : Int) * 6145966676784068571469 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4140044814611546519551 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((34025068421 : Int)+1) * 6145966676784068571469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2005921862172522051917 rfl
  have hBridge5 : (rdn q11EdgeS002G006082F02AtanRatio) = N3.frac (34025068421) 1099511627776 := root129_rdn_cert (34025068421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34025068421 : Int) * 1099511627776 = (34025068421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082F02AtanRatio) = q11EdgeS002G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082F02AtanUp_exact : rup q11EdgeS002G006082F02AtanRatio = q11EdgeS002G006082F02AtanUp := by
  have hBridge1 : q11EdgeS002G006082F02AtanRatio = N3.frac (190190745975000000000) (6145966676784068571469) := rfl
  have hInt2 : 0 < (6145966676784068571469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34025068422 : Int)-1) * 6145966676784068571469 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4140044814611546519550 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (34025068422 : Int) * 6145966676784068571469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2005921862172522051918 rfl
  have hBridge5 : (rup q11EdgeS002G006082F02AtanRatio) = N3.frac (34025068422) 1099511627776 := root129_rup_cert (34025068422 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082F02AtanUp = N3.frac (17012534211) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34025068422 : Int) * 549755813888 = (17012534211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082F02AtanRatio) = q11EdgeS002G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082F02AtanH0 : Rat := ((8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082F02AtanH1 : Rat := ((2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082F02AtanH2 : Rat := ((1223588105077424953178359977146993975214517468366245493509052258527067757293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082F02AtanH3 : Rat := ((144580978888450713872121443360136632943997678367695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082F02AtanH4 : Rat := ((13287764668231437338868767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082F02AtanP1 : Rat := ((1157705281053731433241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082F02AtanP2 : Rat := ((1340281517779699289040496358360132039764081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082F02AtanP3 : Rat := ((1551650991232268508410854123828927955316909614742289875641216521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082F02AtanP4 : Rat := ((1796354546901854381445966848562042289793221879322533603025626005498633618566137774561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082F02AtanP5 : Rat := ((2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082F02AtanP6 : Rat := ((2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082F02AtanH6_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 6 0 = q11EdgeS002G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082F02AtanH5_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 5 1 = q11EdgeS002G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1157705281053731433241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH6)) = q11EdgeS002G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 5 0 q11EdgeS002G006082F02AtanH6 q11EdgeS002G006082F02AtanH5 q11EdgeS002G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e01509999e9bb834 : q11EdgeS002G006082F02AtanH4 = N3.frac (13287764668231437338868767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanH4_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 4 2 = q11EdgeS002G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH4 = N3.frac (13287764668231437338868767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e01509999e9bb834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1157705281053731433241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1157705281053731433241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH5) = N3.frac (-1157705281053731433241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1157705281053731433241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287764668231437338868767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH5)) = N3.frac (13287764668231437338868767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287764668231437338868767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287764668231437338868767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH5)) = q11EdgeS002G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 4 1 q11EdgeS002G006082F02AtanH5 q11EdgeS002G006082F02AtanH4 q11EdgeS002G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_223ecc8c422f940d : q11EdgeS002G006082F02AtanH3 = N3.frac (144580978888450713872121443360136632943997678367695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanH3_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 3 3 = q11EdgeS002G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH3 = N3.frac (144580978888450713872121443360136632943997678367695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_223ecc8c422f940d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH4 = N3.frac (13287764668231437338868767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e01509999e9bb834
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1157705281053731433241 : Int) * (13287764668231437338868767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15383315329810718577622154110769428848520483847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH4) = N3.frac (-15383315329810718577622154110769428848520483847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15383315329810718577622154110769428848520483847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144580978888450713872121443360136632943997678367695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH4)) = N3.frac (144580978888450713872121443360136632943997678367695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144580978888450713872121443360136632943997678367695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144580978888450713872121443360136632943997678367695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH4)) = q11EdgeS002G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 3 2 q11EdgeS002G006082F02AtanH4 q11EdgeS002G006082F02AtanH3 q11EdgeS002G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b96691780074573c : q11EdgeS002G006082F02AtanH2 = N3.frac (1223588105077424953178359977146993975214517468366245493509052258527067757293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanH2_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 2 4 = q11EdgeS002G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH2 = N3.frac (1223588105077424953178359977146993975214517468366245493509052258527067757293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b96691780074573c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH3 = N3.frac (144580978888450713872121443360136632943997678367695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_223ecc8c422f940d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1157705281053731433241 : Int) * (144580978888450713872121443360136632943997678367695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-167382162799077444573038173569711250785774433711688893844167793743549495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH3) = N3.frac (-167382162799077444573038173569711250785774433711688893844167793743549495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-167382162799077444573038173569711250785774433711688893844167793743549495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223588105077424953178359977146993975214517468366245493509052258527067757293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH3)) = N3.frac (1223588105077424953178359977146993975214517468366245493509052258527067757293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223588105077424953178359977146993975214517468366245493509052258527067757293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223588105077424953178359977146993975214517468366245493509052258527067757293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH3)) = q11EdgeS002G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 2 3 q11EdgeS002G006082F02AtanH3 q11EdgeS002G006082F02AtanH2 q11EdgeS002G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_825cb74ee34ca1fa : q11EdgeS002G006082F02AtanH1 = N3.frac (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanH1_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 1 5 = q11EdgeS002G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH1 = N3.frac (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_825cb74ee34ca1fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH2 = N3.frac (1223588105077424953178359977146993975214517468366245493509052258527067757293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b96691780074573c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1157705281053731433241 : Int) * (1223588105077424953178359977146993975214517468366245493509052258527067757293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1416554411082662924758214432470004838258969973417420903983430270074062364321159778525472420376613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH2) = N3.frac (-1416554411082662924758214432470004838258969973417420903983430270074062364321159778525472420376613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1416554411082662924758214432470004838258969973417420903983430270074062364321159778525472420376613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH2)) = N3.frac (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH2)) = q11EdgeS002G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 1 4 q11EdgeS002G006082F02AtanH2 q11EdgeS002G006082F02AtanH1 q11EdgeS002G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_659efe9c2557d4de : q11EdgeS002G006082F02AtanH0 = N3.frac (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanH0_exact : hsum (-q11EdgeS002G006082F02AtanDown ^ 2) 0 6 = q11EdgeS002G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge8 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (-1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082F02AtanH0 = N3.frac (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_659efe9c2557d4de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082F02AtanH1 = N3.frac (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_825cb74ee34ca1fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1157705281053731433241 : Int) * (2465648472077568482241491856193362687527864753348516528384849626764589720912318675497995737991368667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2854494257346264899803339362710712954210660699237543826748749560347540092974832787990910043315137938629016179965129659747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH1) = N3.frac (-2854494257346264899803339362710712954210660699237543826748749560347540092974832787990910043315137938629016179965129659747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2854494257346264899803339362710712954210660699237543826748749560347540092974832787990910043315137938629016179965129659747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH1)) = N3.frac (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082F02AtanDown ^ 2)) * q11EdgeS002G006082F02AtanH1)) = q11EdgeS002G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082F02AtanDown ^ 2) 0 5 q11EdgeS002G006082F02AtanH1 q11EdgeS002G006082F02AtanH0 q11EdgeS002G006082F02AtanH1_exact hBridge33
theorem q11EdgeS002G006082F02AtanP0_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca140f95065d5dbf : q11EdgeS002G006082F02AtanP1 = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP1_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP1 = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca140f95065d5dbf
  have hBridge2 : q11EdgeS002G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP0 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1157705281053731433241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1157705281053731433241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP0 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 0 q11EdgeS002G006082F02AtanP0 q11EdgeS002G006082F02AtanP1 q11EdgeS002G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3c6885819bfa4f2 : q11EdgeS002G006082F02AtanP2 = N3.frac (1340281517779699289040496358360132039764081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP2_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP2 = N3.frac (1340281517779699289040496358360132039764081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3c6885819bfa4f2
  have hBridge2 : q11EdgeS002G006082F02AtanP1 = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca140f95065d5dbf
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1157705281053731433241 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1340281517779699289040496358360132039764081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP1 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (1340281517779699289040496358360132039764081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1340281517779699289040496358360132039764081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1340281517779699289040496358360132039764081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP1 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 1 q11EdgeS002G006082F02AtanP1 q11EdgeS002G006082F02AtanP2 q11EdgeS002G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b64359338edc2f34 : q11EdgeS002G006082F02AtanP3 = N3.frac (1551650991232268508410854123828927955316909614742289875641216521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP3_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP3 = N3.frac (1551650991232268508410854123828927955316909614742289875641216521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b64359338edc2f34
  have hBridge2 : q11EdgeS002G006082F02AtanP2 = N3.frac (1340281517779699289040496358360132039764081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3c6885819bfa4f2
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1340281517779699289040496358360132039764081 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1551650991232268508410854123828927955316909614742289875641216521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP2 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (1551650991232268508410854123828927955316909614742289875641216521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1551650991232268508410854123828927955316909614742289875641216521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1551650991232268508410854123828927955316909614742289875641216521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP2 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 2 q11EdgeS002G006082F02AtanP2 q11EdgeS002G006082F02AtanP3 q11EdgeS002G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6d45cb2a0100527 : q11EdgeS002G006082F02AtanP4 = N3.frac (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP4_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP4 = N3.frac (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d45cb2a0100527
  have hBridge2 : q11EdgeS002G006082F02AtanP3 = N3.frac (1551650991232268508410854123828927955316909614742289875641216521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b64359338edc2f34
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1551650991232268508410854123828927955316909614742289875641216521 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP3 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP3 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 3 q11EdgeS002G006082F02AtanP3 q11EdgeS002G006082F02AtanP4 q11EdgeS002G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f930a39417303ef : q11EdgeS002G006082F02AtanP5 = N3.frac (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP5_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP5 = N3.frac (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f930a39417303ef
  have hBridge2 : q11EdgeS002G006082F02AtanP4 = N3.frac (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d45cb2a0100527
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1796354546901854381445966848562042289793221879322533603025626005498633618566137774561 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP4 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP4 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 4 q11EdgeS002G006082F02AtanP4 q11EdgeS002G006082F02AtanP5 q11EdgeS002G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29b84c408bcc9d7b : q11EdgeS002G006082F02AtanP6 = N3.frac (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanP6_exact : (q11EdgeS002G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G006082F02AtanP6 = N3.frac (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29b84c408bcc9d7b
  have hBridge2 : q11EdgeS002G006082F02AtanP5 = N3.frac (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f930a39417303ef
  have hBridge3 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34025068421 : Int) * (34025068421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1157705281053731433241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082F02AtanDown ^ 2) = (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanDown) := pow_two q11EdgeS002G006082F02AtanDown
  have hBridge10 : (q11EdgeS002G006082F02AtanDown ^ 2) = N3.frac (1157705281053731433241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2079649145593159710507008028806970931811155899837085131625844077494653797824840680575561846618032679582201 : Int) * (1157705281053731433241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082F02AtanP5 * (q11EdgeS002G006082F02AtanDown ^ 2)) = N3.frac (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082F02AtanP5 * (q11EdgeS002G006082F02AtanDown ^ 2)) = q11EdgeS002G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082F02AtanDown ^ 2) 5 q11EdgeS002G006082F02AtanP5 q11EdgeS002G006082F02AtanP6 q11EdgeS002G006082F02AtanP5_exact hBridge19
def q11EdgeS002G006082F02AtanSeries : QI := ⟨((4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Rat) / (45045 * 2 ^ 520)), ((4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F02AtanShifted : QI := ⟨((4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Rat) / (45045 * 2 ^ 520)), ((4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082F02AtanPositive : QI := ⟨((4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082F02AtanValue : QI := ⟨((846547306339 : Rat) / 549755813888), ((211636826585 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_56843512adad7eb6 : q11EdgeS002G006082F02AtanSeries.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21e7d6aef310f971 : q11EdgeS002G006082F02AtanSeries.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanSeries_exact : atser q11EdgeS002G006082F02AtanRatio = q11EdgeS002G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082F02AtanRatio q11EdgeS002G006082F02AtanDown q11EdgeS002G006082F02AtanUp q11EdgeS002G006082F02AtanH0 q11EdgeS002G006082F02AtanP6 q11EdgeS002G006082F02AtanSeries
    q11EdgeS002G006082F02AtanDown_exact q11EdgeS002G006082F02AtanUp_exact q11EdgeS002G006082F02AtanH0_exact q11EdgeS002G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02AtanDown = N3.frac (34025068421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082F02AtanUp = N3.frac (17012534211) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082F02AtanH0 = N3.frac (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_659efe9c2557d4de
  have hBridge7 : q11EdgeS002G006082F02AtanP6 = N3.frac (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29b84c408bcc9d7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34025068421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34025068421 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34025068421 : Int) * (8944641333313791998257956591627725431598219911454021928131485920852996470195379906603730239072362447986775474705604934888093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (304342033367306439403689285837781313570731187869027657700308153141421395581269288560280511118263819862861089230022962741762614303211153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) = N3.frac (304342033367306439403689285837781313570731187869027657700308153141421395581269288560280511118263819862861089230022962741762614303211153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34025068421 : Int) * (2407620798592081403561535932790588565533758843453739182980959427124121689848703589958194607411615229800518475853208376803343441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) = N3.frac (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat)) = N3.frac (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((304342033367306439403689285837781313570731187869027657700308153141421395581269288560280511118263819862861089230022962741762614303211153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) - ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat))) = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((304342033367306439403689285837781313570731187869027657700308153141421395581269288560280511118263819862861089230022962741762614303211153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81919462403918230224982973197049833407146387033827303649215783248123203756632280786475900046813441904088279322180051373104109841586576661 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4783050247712798852685188634508020727170708660821199555488070646608742286242601036237354167960571530018642979176497526749406317660871771838849493245204283482429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) + ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat))) = N3.frac (4783050247712798852685188634508020727170708660821199555488070646608742286242601036237354167960571530018642979176497526749406317660871771838849493245204283482429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17012534211 : Int) * 1099511627776 - (34025068421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082F02AtanUp - q11EdgeS002G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4783050247712798852685188634508020727170708660821199555488070646608742286242601036237354167960571530018642979176497526749406317660871771838849493245204283482429 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) + ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F02AtanUp - q11EdgeS002G006082F02AtanDown)) = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082F02AtanSeries.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56843512adad7eb6
  have hBridge52 : q11EdgeS002G006082F02AtanSeries.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21e7d6aef310f971
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) - ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat))) = q11EdgeS002G006082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanH0) + ((q11EdgeS002G006082F02AtanDown * q11EdgeS002G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G006082F02AtanUp - q11EdgeS002G006082F02AtanDown)) = q11EdgeS002G006082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8c4df71ab441cc30 : q11EdgeS002G006082F02AtanShifted.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60843c58744d3f53 : q11EdgeS002G006082F02AtanShifted.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanShifted_exact : atanS q11EdgeS002G006082F02AtanReduced = q11EdgeS002G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082F02AtanReduced q11EdgeS002G006082F02AtanRatio q11EdgeS002G006082F02AtanIndex q11EdgeS002G006082F02AtanSeries q11EdgeS002G006082F02AtanShifted
    q11EdgeS002G006082F02AtanIndex_exact q11EdgeS002G006082F02AtanRatio_exact q11EdgeS002G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02AtanSeries.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56843512adad7eb6
  have hBridge5 : q11EdgeS002G006082F02AtanSeries.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21e7d6aef310f971
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082F02AtanSeries.lo) = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082F02AtanSeries.hi) = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082F02AtanShifted.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c4df71ab441cc30
  have hBridge17 : q11EdgeS002G006082F02AtanShifted.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60843c58744d3f53
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082F02AtanSeries.lo) = q11EdgeS002G006082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082F02AtanSeries.hi) = q11EdgeS002G006082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0115ac26d97f8847 : q11EdgeS002G006082F02AtanPositive.lo = N3.frac (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c4c954c05b67c2e : q11EdgeS002G006082F02AtanPositive.hi = N3.frac (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082F02AtanPositive_exact : atanP q11EdgeS002G006082F02AtanMagnitude = q11EdgeS002G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082F02AtanMagnitude q11EdgeS002G006082F02AtanReduced q11EdgeS002G006082F02AtanShifted q11EdgeS002G006082F02AtanPositive
    q11EdgeS002G006082F02AtanReduced_exact q11EdgeS002G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02AtanMagnitude = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (6145966676784068571469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5955775930809068571468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082F02AtanShifted.lo = N3.frac (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c4df71ab441cc30
  have hBridge24 : q11EdgeS002G006082F02AtanShifted.hi = N3.frac (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60843c58744d3f53
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4783050247853418016134172504570604774386741837063645158824414272099193011488925906212490510318890718431137975017391930861770078989197225903323034056826124460349 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F02AtanShifted.hi) = N3.frac (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4783050247712798852117486760048867391711576656565644209976546184464319071953535658327860365927109824168364991852080374354074541958164015823238012043009307221699 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F02AtanShifted.lo) = N3.frac (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082F02AtanPositive.lo = N3.frac (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0115ac26d97f8847
  have hBridge46 : q11EdgeS002G006082F02AtanPositive.hi = N3.frac (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c4c954c05b67c2e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082F02AtanShifted.hi) = q11EdgeS002G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082F02AtanShifted.lo) = q11EdgeS002G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082F02AtanValue_exact : atanI q11EdgeS002G006082F02AtanArgument = q11EdgeS002G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082F02AtanArgument q11EdgeS002G006082F02AtanMagnitude q11EdgeS002G006082F02AtanPositive q11EdgeS002G006082F02AtanValue
    q11EdgeS002G006082F02AtanMagnitude_exact q11EdgeS002G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02AtanArgument = N3.frac (6145966676784068571469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (6145966676784068571469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145966676784068571469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082F02AtanPositive.lo = N3.frac (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0115ac26d97f8847
  have hBridge10 : q11EdgeS002G006082F02AtanPositive.hi = N3.frac (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c4c954c05b67c2e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693094612678 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142651970425265296851253907561169692298217350108695789533756982038086061804885020217901526631660938596937999986261065812573325110810823651683984670812944320112748749737951232 rfl
  have hInt13 : (4541045152182932324834808025641541972147858192175887929245242655518178349288460756199736125790303803945423096083790896079659176241108764473584545402634721989472187651263186807 : Int) * 1099511627776 < ((1693094612678 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2806345628228368913843628690310814383933755469171501279311740211479720875376086286276436499544746116580295813744257802159630501311377326950059685834455894079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082F02AtanPositive.lo) = N3.frac (1693094612678) 1099511627776 := root129_rdn_cert (1693094612678 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693094612680 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142651998543122261124739750305122268480885616233381813397558088007389197405410385146458049586577771774679892613464300156378982213320621470719231581548439225878453218101428223 rfl
  have hInt17 : (4541045152185614422551897636142320087786659089473452518603145609054636592085374365974939108237587538008236372960227122115350939506672850399750897138463787460930498594121562249 : Int) * 1099511627776 ≤ (1693094612680 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2806345600110511949570142847566861807751087203046815255447939105510417739775560921347879976589829283402553921117054567815824844208867529131024438923720399174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082F02AtanPositive.hi) = N3.frac (1693094612680) 1099511627776 := root129_rup_cert (1693094612680 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082F02AtanValue.lo = N3.frac (846547306339) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G006082F02AtanValue.hi = N3.frac (211636826585) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693094612678 : Int) * 549755813888 = (846547306339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082F02AtanPositive.lo) = q11EdgeS002G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693094612680 : Int) * 137438953472 = (211636826585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082F02AtanPositive.hi) = q11EdgeS002G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082F02 : EV := ⟨⟨((1712585609285 : Rat) / 549755813888), ((1712585609347 : Rat) / 549755813888)⟩, ⟨((3493645924387 : Rat) / 2199023255552), ((3493645924437 : Rat) / 2199023255552)⟩, ⟨((846547306339 : Rat) / 549755813888), ((211636826585 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G006082F02AtU_exact : edge q11EdgeS002G006082F02U q11EdgeS002G006082Y = q11EdgeS002G006082F02 := by
  refine q11Edge082_exact q11EdgeS002G006082F02U q11EdgeS002G006082Y q11EdgeS002G006082F02LogArgument q11EdgeS002G006082F02AtanArgument q11EdgeS002G006082F02LogValue q11EdgeS002G006082F02AtanValue q11EdgeS002G006082F02
    q11EdgeS002G006082F02LogArgument_exact q11EdgeS002G006082F02AtanArgument_exact q11EdgeS002G006082F02LogValue_exact q11EdgeS002G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082F02U = N3.frac (6145966676784068571469) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (6145966676784068571469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145966676784068571469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082F02LogValue.lo = N3.frac (3493645924387) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082F02LogValue.hi = N3.frac (3493645924437) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3493645924387 : Int) * (2199023255552 : Int) = (3493645924387 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) = N3.frac (3493645924387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3493645924437 : Int) * (2199023255552 : Int) = (3493645924437 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) = N3.frac (3493645924437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082F02AtanValue.lo = N3.frac (846547306339) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G006082F02AtanValue.hi = N3.frac (211636826585) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3493645924387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294622668835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (1294622668835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6145966676784068571469 : Int) * (1294622668835 : Int) * (552182745864797430228935770112000 : Int) = (1591341556333833337800968543293723 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (1591341556333833337800968543293723) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (846547306339 : Int) * (2156963851034364961831780352 : Int) = (503142074049191425736015625 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.lo) = N3.frac (503142074049191425736015625) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1591341556333833337800968543293723 : Int) * 2156963851034364961831780352 + (503142074049191425736015625 : Int) * 552182745864797430228935770112000) * (552182745864797430228935770112000 : Int) = (1720145927290426342789388543293723 : Int) * 552182745864797430228935770112000 * 2156963851034364961831780352 := rfl
  have hBridge57 : ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.lo)) = N3.frac (1720145927290426342789388543293723) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3493645924437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294622668885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (1294622668885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6145966676784068571469 : Int) * (1294622668885 : Int) * (552182745864797430228935770112000 : Int) = (1591341556395293004568809229008413 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (1591341556395293004568809229008413) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (211636826585 : Int) * (539240962758591240457945088 : Int) = (125785518512446442954296875 : Int) * 251103640887230281 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.hi) = N3.frac (125785518512446442954296875) (539240962758591240457945088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1591341556395293004568809229008413 : Int) * 539240962758591240457945088 + (125785518512446442954296875 : Int) * 552182745864797430228935770112000) * (552182745864797430228935770112000 : Int) = (1720145927352038162154009229008413 : Int) * 552182745864797430228935770112000 * 539240962758591240457945088 := rfl
  have hBridge77 : ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.hi)) = N3.frac (1720145927352038162154009229008413) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552182745864797430228935770112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3425171218570 : Int) * 552182745864797430228935770112000 ≤ (1720145927290426342789388543293723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296766697942671787826398833410048 rfl
  have hInt80 : (1720145927290426342789388543293723 : Int) * 1099511627776 < ((3425171218570 : Int)+1) * 552182745864797430228935770112000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255416047922125642402536936701951 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.lo))) = N3.frac (3425171218570) 1099511627776 := root129_rdn_cert (3425171218570 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552182745864797430228935770112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3425171218694 : Int)-1) * 552182745864797430228935770112000 < (1720145927352038162154009229008413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121200756407556084627410924863487 rfl
  have hInt84 : (1720145927352038162154009229008413 : Int) * 1099511627776 ≤ (3425171218694 : Int) * 552182745864797430228935770112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430981989457241345601524845248512 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.hi))) = N3.frac (3425171218694) 1099511627776 := root129_rup_cert (3425171218694 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082F02.g.lo = N3.frac (1712585609285) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3425171218570 : Int) * 549755813888 = (1712585609285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.lo))) = q11EdgeS002G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082F02.g.hi = N3.frac (1712585609347) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3425171218694 : Int) * 549755813888 = (1712585609347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082F02AtanValue.hi))) = q11EdgeS002G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082F02.l.lo = N3.frac (3493645924387) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3493645924387 : Int) * 2199023255552 = (3493645924387 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.lo) = q11EdgeS002G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082F02.l.hi = N3.frac (3493645924437) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3493645924437 : Int) * 2199023255552 = (3493645924437 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082F02LogValue.hi) = q11EdgeS002G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082F02.a.lo = N3.frac (846547306339) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846547306339 : Int) * 549755813888 = (846547306339 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G006082F02AtanValue.lo = q11EdgeS002G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082F02.a.hi = N3.frac (211636826585) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211636826585 : Int) * 137438953472 = (211636826585 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G006082F02AtanValue.hi = q11EdgeS002G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082F02_exact : edge (q11EdgeS002G006082X + frequencyEdge 2) q11EdgeS002G006082Y = q11EdgeS002G006082F02 := by
  rw [q11EdgeS002G006082F02U_exact]
  exact q11EdgeS002G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
