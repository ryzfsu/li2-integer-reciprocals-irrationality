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
def q11EdgeS002G006082P06U : Rat := ((1751652961257538653969 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082P06LogArgument : Rat := ((3104460616536831191360457662706164319452961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082P06AtanArgument : Rat := ((583884320419179551323 : Rat) / 63396915325000000000)
theorem q11EdgeS002G006082P06U_exact : q11EdgeS002G006082X - pinnedEdge 6 = q11EdgeS002G006082P06U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (32 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (1751652961257538653969 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 6) = N3.frac (1751652961257538653969) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P06U = N3.frac (1751652961257538653969) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1751652961257538653969 : Int) * 1255518204436151405000 = (1751652961257538653969 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 6) = q11EdgeS002G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P06LogArgument_exact : q11EdgeS002G006082P06U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P06LogArgument := by
  have hBridge1 : q11EdgeS002G006082P06U = N3.frac (1751652961257538653969) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1751652961257538653969 : Int) * (1751652961257538653969 : Int) * (1576325961670577673545581288083474025000000 : Int) = (3068288096682304212659832662706164319452961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082P06U * q11EdgeS002G006082P06U) = N3.frac (3068288096682304212659832662706164319452961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06U ^ 2) = (q11EdgeS002G006082P06U * q11EdgeS002G006082P06U) := pow_two q11EdgeS002G006082P06U
  have hBridge8 : (q11EdgeS002G006082P06U ^ 2) = N3.frac (3068288096682304212659832662706164319452961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3068288096682304212659832662706164319452961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P06U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P06LogArgument = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 = (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P06U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P06AtanArgument_exact : q11EdgeS002G006082P06U / q11EdgeS002G006082Y = q11EdgeS002G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P06U = N3.frac (1751652961257538653969) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1751652961257538653969 : Int) * 251103640887230281 * (63396915325000000000 : Int) = (583884320419179551323 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P06U / q11EdgeS002G006082Y) = N3.frac (583884320419179551323) (63396915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P06AtanArgument = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hInt10 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (583884320419179551323 : Int) * 63396915325000000000 = (583884320419179551323 : Int) * 63396915325000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P06U / q11EdgeS002G006082Y) = q11EdgeS002G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P06LogK : Int := 1
def q11EdgeS002G006082P06LogDown : Rat := ((1082704538545 : Rat) / 1099511627776)
def q11EdgeS002G006082P06LogUp : Rat := ((541352269273 : Rat) / 549755813888)
def q11EdgeS002G006082P06LogY : Rat := ((-16807089231 : Rat) / 2182216166321)
theorem q11EdgeS002G006082P06LogK_exact : logRed q11EdgeS002G006082P06LogArgument = q11EdgeS002G006082P06LogK := by
  have hBridge1 : q11EdgeS002G006082P06LogArgument = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (327635259205385939255554817595324386932641 : Int) * 3104460616536831191360457662706164319452961 + (-645254080389572388674581398592946541627035 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P06LogArgument.num = (3104460616536831191360457662706164319452961 : Int) ∧ q11EdgeS002G006082P06LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (327635259205385939255554817595324386932641) (-645254080389572388674581398592946541627035) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3104460616536831191360457662706164319452961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3104460616536831191360457662706164319452961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3104460616536831191360457662706164319452961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3152651923341155347091162576166948050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3104460616536831191360457662706164319452961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (3104460616536831191360457662706164319452961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3152651923341155347091162576166948050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152651923341155347091162576166948049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3104460616536831191360457662706164319452961 : Int) * 3 ≤ (4 : Int) * 3152651923341155347091162576166948050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3297225843754127814283277316549299241641117 rfl
  have hBridge42 : (q11EdgeS002G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3152651923341155347091162576166948050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152651923341155347091162576166948049999999 rfl
  have hInt45 : (2 : Int) * 3152651923341155347091162576166948050000000 ≤ (3104460616536831191360457662706164319452961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3008078002928182879899047835784596858358883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3104460616536831191360457662706164319452961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G006082P06LogDown_exact : rdn (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK) = q11EdgeS002G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogArgument = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3152651923341155347091162576166948050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104460616536831191360457662706164319452961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK) = N3.frac (3104460616536831191360457662706164319452961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3152651923341155347091162576166948050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082704538545 : Int) * 3152651923341155347091162576166948050000000 ≤ (3104460616536831191360457662706164319452961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803492390169667605978196714818823723044736 rfl
  have hInt18 : (3104460616536831191360457662706164319452961 : Int) * 1099511627776 < ((1082704538545 : Int)+1) * 3152651923341155347091162576166948050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349159533171487741112965861348124326955263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK)) = N3.frac (1082704538545) 1099511627776 := root129_rdn_cert (1082704538545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P06LogDown = N3.frac (1082704538545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082704538545 : Int) * 1099511627776 = (1082704538545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK)) = q11EdgeS002G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P06LogUp_exact : rup (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK) = q11EdgeS002G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogArgument = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3152651923341155347091162576166948050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104460616536831191360457662706164319452961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (3104460616536831191360457662706164319452961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK) = N3.frac (3104460616536831191360457662706164319452961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3152651923341155347091162576166948050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082704538546 : Int)-1) * 3152651923341155347091162576166948050000000 < (3104460616536831191360457662706164319452961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803492390169667605978196714818823723044735 rfl
  have hInt18 : (3104460616536831191360457662706164319452961 : Int) * 1099511627776 ≤ (1082704538546 : Int) * 3152651923341155347091162576166948050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349159533171487741112965861348124326955264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK)) = N3.frac (1082704538546) 1099511627776 := root129_rup_cert (1082704538546 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P06LogUp = N3.frac (541352269273) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082704538546 : Int) * 549755813888 = (541352269273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P06LogArgument / pow2z q11EdgeS002G006082P06LogK)) = q11EdgeS002G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P06LogY_exact : logCoordinate q11EdgeS002G006082P06LogDown = q11EdgeS002G006082P06LogY := by
  have hBridge1 : q11EdgeS002G006082P06LogDown = N3.frac (1082704538545) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082704538545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-16807089231 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P06LogDown - (1 : Rat)) = N3.frac (-16807089231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082704538545 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2182216166321 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P06LogDown + (1 : Rat)) = N3.frac (2182216166321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16807089231 : Int) * 1099511627776 * (2182216166321 : Int) = (-16807089231 : Int) * 1099511627776 * (2182216166321 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P06LogDown - (1 : Rat)) / (q11EdgeS002G006082P06LogDown + (1 : Rat))) = N3.frac (-16807089231) (2182216166321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P06LogDown = ((q11EdgeS002G006082P06LogDown - (1 : Rat)) / (q11EdgeS002G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P06LogDown = N3.frac (-16807089231) (2182216166321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt23 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16807089231 : Int) * 2182216166321 = (-16807089231 : Int) * 2182216166321 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P06LogDown = q11EdgeS002G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P06LogH0 : Rat := ((942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292 : Rat) / 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385)
def q11EdgeS002G006082P06LogH1 : Rat := ((197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761 : Rat) / 593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955)
def q11EdgeS002G006082P06LogH2 : Rat := ((8315641148191350089230053679244784196785662032119903329701608120935274008672 : Rat) / 41576444053679254682664514505694149842289604632942986591763139434996821159585)
def q11EdgeS002G006082P06LogH3 : Rat := ((249461654107104748783056992664156119500620310121591 : Rat) / 1746151013476902558241063654565882702355204263079437)
def q11EdgeS002G006082P06LogH4 : Rat := ((52385283666315714846967700 : Rat) / 471444672258719511132829059)
def q11EdgeS002G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P06LogP1 : Rat := ((282478248418796171361 : Rat) / 4762067396552722334675041)
def q11EdgeS002G006082P06LogP2 : Rat := ((79793960829751121685716344202632076592321 : Rat) / 22677285889310422834299527981375100030587068351681)
def q11EdgeS002G006082P06LogP3 : Rat := ((22540058289586128423045332039797691257124608389400942452718881 : Rat) / 107990763775790271903024713001802986603349622423228536601982180350641093921)
def q11EdgeS002G006082P06LogP4 : Rat := ((6367076184899856315977289020006563679167734475015009000770427652964244127636167041 : Rat) / 514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761)
def q11EdgeS002G006082P06LogP5 : Rat := ((1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801 : Rat) / 2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201)
def q11EdgeS002G006082P06LogP6 : Rat := ((508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161 : Rat) / 11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241)
theorem q11EdgeS002G006082P06LogH6_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 6 0 = q11EdgeS002G006082P06LogH6 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P06LogH5_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 5 1 = q11EdgeS002G006082P06LogH5 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4762067396552722334675041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH6)) = q11EdgeS002G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 5 0 q11EdgeS002G006082P06LogH6 q11EdgeS002G006082P06LogH5 q11EdgeS002G006082P06LogH6_exact hBridge32
theorem q11EdgeS002G006082P06LogH4_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 4 2 = q11EdgeS002G006082P06LogH4 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH4 = N3.frac (52385283666315714846967700) (471444672258719511132829059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52382741362079945681425451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (1 : Int) * (52382741362079945681425451 : Int) = (282478248418796171361 : Int) * 4762067396552722334675041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH5) = N3.frac (282478248418796171361) (52382741362079945681425451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52382741362079945681425451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471444672258719511132829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52382741362079945681425451 + (282478248418796171361 : Int) * 9) * (471444672258719511132829059 : Int) = (52385283666315714846967700 : Int) * 9 * 52382741362079945681425451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH5)) = N3.frac (52385283666315714846967700) (471444672258719511132829059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471444672258719511132829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471444672258719511132829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52385283666315714846967700 : Int) * 471444672258719511132829059 = (52385283666315714846967700 : Int) * 471444672258719511132829059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH5)) = q11EdgeS002G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 4 1 q11EdgeS002G006082P06LogH5 q11EdgeS002G006082P06LogH4 q11EdgeS002G006082P06LogH5_exact hBridge32
theorem q11EdgeS002G006082P06LogH3_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 3 3 = q11EdgeS002G006082P06LogH3 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH3 = N3.frac (249461654107104748783056992664156119500620310121591) (1746151013476902558241063654565882702355204263079437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH4 = N3.frac (52385283666315714846967700) (471444672258719511132829059) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471444672258719511132829059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249450144782414651177294807795126100336457751868491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (52385283666315714846967700 : Int) * (249450144782414651177294807795126100336457751868491 : Int) = (1644189241442515108883552718574166308936893300 : Int) * 4762067396552722334675041 * 471444672258719511132829059 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH4) = N3.frac (1644189241442515108883552718574166308936893300) (249450144782414651177294807795126100336457751868491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249450144782414651177294807795126100336457751868491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1746151013476902558241063654565882702355204263079437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249450144782414651177294807795126100336457751868491 + (1644189241442515108883552718574166308936893300 : Int) * 7) * (1746151013476902558241063654565882702355204263079437 : Int) = (249461654107104748783056992664156119500620310121591 : Int) * 7 * 249450144782414651177294807795126100336457751868491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH4)) = N3.frac (249461654107104748783056992664156119500620310121591) (1746151013476902558241063654565882702355204263079437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1746151013476902558241063654565882702355204263079437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1746151013476902558241063654565882702355204263079437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249461654107104748783056992664156119500620310121591 : Int) * 1746151013476902558241063654565882702355204263079437 = (249461654107104748783056992664156119500620310121591 : Int) * 1746151013476902558241063654565882702355204263079437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH4)) = q11EdgeS002G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 3 2 q11EdgeS002G006082P06LogH4 q11EdgeS002G006082P06LogH3 q11EdgeS002G006082P06LogH4_exact hBridge32
theorem q11EdgeS002G006082P06LogH2_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 2 4 = q11EdgeS002G006082P06LogH2 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH2 = N3.frac (8315641148191350089230053679244784196785662032119903329701608120935274008672) (41576444053679254682664514505694149842289604632942986591763139434996821159585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH3 = N3.frac (249461654107104748783056992664156119500620310121591) (1746151013476902558241063654565882702355204263079437) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1746151013476902558241063654565882702355204263079437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8315288810735850936532902901138829968457920926588597318352627886999364231917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (249461654107104748783056992664156119500620310121591 : Int) * (8315288810735850936532902901138829968457920926588597318352627886999364231917 : Int) = (70467491099830539430155621190845665548221106261202269796046787181955351 : Int) * 4762067396552722334675041 * 1746151013476902558241063654565882702355204263079437 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH3) = N3.frac (70467491099830539430155621190845665548221106261202269796046787181955351) (8315288810735850936532902901138829968457920926588597318352627886999364231917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8315288810735850936532902901138829968457920926588597318352627886999364231917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41576444053679254682664514505694149842289604632942986591763139434996821159585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8315288810735850936532902901138829968457920926588597318352627886999364231917 + (70467491099830539430155621190845665548221106261202269796046787181955351 : Int) * 5) * (41576444053679254682664514505694149842289604632942986591763139434996821159585 : Int) = (8315641148191350089230053679244784196785662032119903329701608120935274008672 : Int) * 5 * 8315288810735850936532902901138829968457920926588597318352627886999364231917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH3)) = N3.frac (8315641148191350089230053679244784196785662032119903329701608120935274008672) (41576444053679254682664514505694149842289604632942986591763139434996821159585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41576444053679254682664514505694149842289604632942986591763139434996821159585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41576444053679254682664514505694149842289604632942986591763139434996821159585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8315641148191350089230053679244784196785662032119903329701608120935274008672 : Int) * 41576444053679254682664514505694149842289604632942986591763139434996821159585 = (8315641148191350089230053679244784196785662032119903329701608120935274008672 : Int) * 41576444053679254682664514505694149842289604632942986591763139434996821159585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH3)) = q11EdgeS002G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 2 3 q11EdgeS002G006082P06LogH3 q11EdgeS002G006082P06LogH2 q11EdgeS002G006082P06LogH3_exact hBridge32
theorem q11EdgeS002G006082P06LogH1_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 1 5 = q11EdgeS002G006082P06LogH1 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH1 = N3.frac (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761) (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH2 = N3.frac (8315641148191350089230053679244784196785662032119903329701608120935274008672) (41576444053679254682664514505694149842289604632942986591763139434996821159585) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41576444053679254682664514505694149842289604632942986591763139434996821159585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (8315641148191350089230053679244784196785662032119903329701608120935274008672 : Int) * (197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985 : Int) = (2348987746020359617234876679446152804250328213895862880294995145748837478982081591981288312042592 : Int) * 4762067396552722334675041 * 41576444053679254682664514505694149842289604632942986591763139434996821159585 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH2) = N3.frac (2348987746020359617234876679446152804250328213895862880294995145748837478982081591981288312042592) (197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985 + (2348987746020359617234876679446152804250328213895862880294995145748837478982081591981288312042592 : Int) * 3) * (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 : Int) = (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761 : Int) * 3 * 197989828692624281790732834239757624868710531539682670755846886296956717623271907071906096823777417985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH2)) = N3.frac (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761) (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761 : Int) * 593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 = (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761 : Int) * 593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH2)) = q11EdgeS002G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 1 4 q11EdgeS002G006082P06LogH2 q11EdgeS002G006082P06LogH1 q11EdgeS002G006082P06LogH2_exact hBridge32
theorem q11EdgeS002G006082P06LogH0_exact : hsum (q11EdgeS002G006082P06LogY ^ 2) 0 6 = q11EdgeS002G006082P06LogH0 := by
  have hBridge1 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt2 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge6 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge8 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P06LogH0 = N3.frac (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292) (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P06LogH1 = N3.frac (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761) (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955) := rfl
  have hInt19 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282478248418796171361 : Int) * (197996875655862342869584538869795963327123282524324358344487771282393964135708853316682040688713545761 : Int) * (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) = (18643270209220726336363556012155108951169757084044052018701615572419943722193436149825248406543500297552253099055223716907 : Int) * 4762067396552722334675041 * 593969486077872845372198502719272874606131594619048012267540658890870152869815721215718290471332253955 := rfl
  have hBridge23 : ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH1) = N3.frac (18643270209220726336363556012155108951169757084044052018701615572419943722193436149825248406543500297552253099055223716907) (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 + (18643270209220726336363556012155108951169757084044052018701615572419943722193436149825248406543500297552253099055223716907 : Int) * 1) * (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) = (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292 : Int) * 1 * 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH1)) = N3.frac (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292) (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292 : Int) * 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 = (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292 : Int) * 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P06LogY ^ 2) * q11EdgeS002G006082P06LogH1)) = q11EdgeS002G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 0 5 q11EdgeS002G006082P06LogH1 q11EdgeS002G006082P06LogH0 q11EdgeS002G006082P06LogH1_exact hBridge32
theorem q11EdgeS002G006082P06LogP0_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P06LogP0 := by
  have hBridge1 : q11EdgeS002G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P06LogP1_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P06LogP1 := by
  have hBridge1 : q11EdgeS002G006082P06LogP1 = N3.frac (282478248418796171361) (4762067396552722334675041) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (282478248418796171361 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 1 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP0 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282478248418796171361 : Int) * 4762067396552722334675041 = (282478248418796171361 : Int) * 4762067396552722334675041 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP0 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 0 q11EdgeS002G006082P06LogP0 q11EdgeS002G006082P06LogP1 q11EdgeS002G006082P06LogP0_exact hBridge19
theorem q11EdgeS002G006082P06LogP2_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P06LogP2 := by
  have hBridge1 : q11EdgeS002G006082P06LogP2 = N3.frac (79793960829751121685716344202632076592321) (22677285889310422834299527981375100030587068351681) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP1 = N3.frac (282478248418796171361) (4762067396552722334675041) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22677285889310422834299527981375100030587068351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282478248418796171361 : Int) * (282478248418796171361 : Int) * (22677285889310422834299527981375100030587068351681 : Int) = (79793960829751121685716344202632076592321 : Int) * 4762067396552722334675041 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP1 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (79793960829751121685716344202632076592321) (22677285889310422834299527981375100030587068351681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22677285889310422834299527981375100030587068351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22677285889310422834299527981375100030587068351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79793960829751121685716344202632076592321 : Int) * 22677285889310422834299527981375100030587068351681 = (79793960829751121685716344202632076592321 : Int) * 22677285889310422834299527981375100030587068351681 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP1 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 1 q11EdgeS002G006082P06LogP1 q11EdgeS002G006082P06LogP2 q11EdgeS002G006082P06LogP1_exact hBridge19
theorem q11EdgeS002G006082P06LogP3_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P06LogP3 := by
  have hBridge1 : q11EdgeS002G006082P06LogP3 = N3.frac (22540058289586128423045332039797691257124608389400942452718881) (107990763775790271903024713001802986603349622423228536601982180350641093921) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP2 = N3.frac (79793960829751121685716344202632076592321) (22677285889310422834299527981375100030587068351681) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (22677285889310422834299527981375100030587068351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107990763775790271903024713001802986603349622423228536601982180350641093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79793960829751121685716344202632076592321 : Int) * (282478248418796171361 : Int) * (107990763775790271903024713001802986603349622423228536601982180350641093921 : Int) = (22540058289586128423045332039797691257124608389400942452718881 : Int) * 22677285889310422834299527981375100030587068351681 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP2 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (22540058289586128423045332039797691257124608389400942452718881) (107990763775790271903024713001802986603349622423228536601982180350641093921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107990763775790271903024713001802986603349622423228536601982180350641093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107990763775790271903024713001802986603349622423228536601982180350641093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22540058289586128423045332039797691257124608389400942452718881 : Int) * 107990763775790271903024713001802986603349622423228536601982180350641093921 = (22540058289586128423045332039797691257124608389400942452718881 : Int) * 107990763775790271903024713001802986603349622423228536601982180350641093921 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP2 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 2 q11EdgeS002G006082P06LogP2 q11EdgeS002G006082P06LogP3 q11EdgeS002G006082P06LogP2_exact hBridge19
theorem q11EdgeS002G006082P06LogP4_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P06LogP4 := by
  have hBridge1 : q11EdgeS002G006082P06LogP4 = N3.frac (6367076184899856315977289020006563679167734475015009000770427652964244127636167041) (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP3 = N3.frac (22540058289586128423045332039797691257124608389400942452718881) (107990763775790271903024713001802986603349622423228536601982180350641093921) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (107990763775790271903024713001802986603349622423228536601982180350641093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22540058289586128423045332039797691257124608389400942452718881 : Int) * (282478248418796171361 : Int) * (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 : Int) = (6367076184899856315977289020006563679167734475015009000770427652964244127636167041 : Int) * 107990763775790271903024713001802986603349622423228536601982180350641093921 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP3 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (6367076184899856315977289020006563679167734475015009000770427652964244127636167041) (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6367076184899856315977289020006563679167734475015009000770427652964244127636167041 : Int) * 514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 = (6367076184899856315977289020006563679167734475015009000770427652964244127636167041 : Int) * 514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP3 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 3 q11EdgeS002G006082P06LogP3 q11EdgeS002G006082P06LogP4 q11EdgeS002G006082P06LogP3_exact hBridge19
theorem q11EdgeS002G006082P06LogP5_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P06LogP5 := by
  have hBridge1 : q11EdgeS002G006082P06LogP5 = N3.frac (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801) (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP4 = N3.frac (6367076184899856315977289020006563679167734475015009000770427652964244127636167041) (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6367076184899856315977289020006563679167734475015009000770427652964244127636167041 : Int) * (282478248418796171361 : Int) * (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 : Int) = (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801 : Int) * 514259295305517615040864504518850973684962419583591352612589315057030435385121836550405446295525761 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP4 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801) (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801 : Int) * 2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 = (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801 : Int) * 2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP4 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 4 q11EdgeS002G006082P06LogP4 q11EdgeS002G006082P06LogP5 q11EdgeS002G006082P06LogP4_exact hBridge19
theorem q11EdgeS002G006082P06LogP6_exact : (q11EdgeS002G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P06LogP6 := by
  have hBridge1 : q11EdgeS002G006082P06LogP6 = N3.frac (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161) (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241) := rfl
  have hBridge2 : q11EdgeS002G006082P06LogP5 = N3.frac (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801) (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201) := rfl
  have hBridge3 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hInt4 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge8 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge10 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge9.trans hBridge8
  have hInt11 : (2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1798560528259542596588861356491393951198628332556928669302394136153701088191019470460378335963856312801 : Int) * (282478248418796171361 : Int) * (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 : Int) = (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161 : Int) * 2448937423548583891819387112848746939858226586952526966245751633567430971187911510504840498890066843725785251249824179231201 * 4762067396552722334675041 := rfl
  have hBridge15 : (q11EdgeS002G006082P06LogP5 * (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161) (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161 : Int) * 11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 = (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161 : Int) * 11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 := rfl
  have hBridge19 : (q11EdgeS002G006082P06LogP5 * (q11EdgeS002G006082P06LogY ^ 2)) = q11EdgeS002G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06LogY ^ 2) 5 q11EdgeS002G006082P06LogP5 q11EdgeS002G006082P06LogP6 q11EdgeS002G006082P06LogP5_exact hBridge19
def q11EdgeS002G006082P06LogPositive : QI := ⟨((745186515075 : Rat) / 1099511627776), ((745186515077 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P06LogPositive_exact : logPos q11EdgeS002G006082P06LogArgument q11EdgeS002G006082P06LogK = q11EdgeS002G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P06LogArgument q11EdgeS002G006082P06LogK q11EdgeS002G006082P06LogDown q11EdgeS002G006082P06LogUp q11EdgeS002G006082P06LogY q11EdgeS002G006082P06LogH0 q11EdgeS002G006082P06LogP6 q11EdgeS002G006082P06LogPositive
    q11EdgeS002G006082P06LogDown_exact q11EdgeS002G006082P06LogUp_exact q11EdgeS002G006082P06LogY_exact q11EdgeS002G006082P06LogH0_exact q11EdgeS002G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06LogDown = N3.frac (1082704538545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P06LogUp = N3.frac (541352269273) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082P06LogY = N3.frac (-16807089231) (2182216166321) := rfl
  have hBridge7 : q11EdgeS002G006082P06LogH0 = N3.frac (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292) (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385) := rfl
  have hBridge8 : q11EdgeS002G006082P06LogP6 = N3.frac (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161) (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082704538545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082704538544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2182216166321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182216166320 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16807089231 : Int) * 1 < (0 : Int) * 2182216166321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16807089230 rfl
  have hBridge16 : q11EdgeS002G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P06LogY) = N3.frac (16807089231) (2182216166321) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16807089231) (2182216166321))
  have hInt18 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16807089231 : Int) * (942859551336414019076800402002779726954368405733806926056633080539033343851068124980513417321082278334724873984281364227729292 : Int) * (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) = (-15846724611611735718183120598437389980959885660415305039559651144045942988589207151207349141108170829464499042889047379985857615156454452 : Int) * 2182216166321 * 942840908066204798350464038446767571845417235976722882004614378923460923907345931544363592072675734834427321731182309004012385 := rfl
  have hBridge22 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0) = N3.frac (-15846724611611735718183120598437389980959885660415305039559651144045942988589207151207349141108170829464499042889047379985857615156454452) (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15846724611611735718183120598437389980959885660415305039559651144045942988589207151207349141108170829464499042889047379985857615156454452 : Int) * (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) = (-31693449223223471436366241196874779961919771320830610079119302288091885977178414302414698282216341658928998085778094759971715230312908904 : Int) * 1 * 2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) = N3.frac (-31693449223223471436366241196874779961919771320830610079119302288091885977178414302414698282216341658928998085778094759971715230312908904) (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25449015975566459882861939773481371120045873938049004121820798736695712388368035109009454821199232636066461763221003599652199284293175087716311105318431012517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16807089231 : Int) * (508054227697940345161906416661100065129426762291782193275172872063190097080079635713953789412437605712977650126189213892161 : Int) * (25449015975566459882861939773481371120045873938049004121820798736695712388368035109009454821199232636066461763221003599652199284293175087716311105318431012517361 : Int) = (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 2182216166321 * 11662005060878536383420747509210465252134565385725315277039778163189514011685770414762073812838121437574129299965834866958439667245832306115543154241 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) = N3.frac (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191) (25449015975566459882861939773481371120045873938049004121820798736695712388368035109009454821199232636066461763221003599652199284293175087716311105318431012517361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2182216166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16807089231 : Int) * (-16807089231 : Int) * (4762067396552722334675041 : Int) = (282478248418796171361 : Int) * 2182216166321 * 2182216166321 := rfl
  have hBridge37 : (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) = N3.frac (282478248418796171361) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P06LogY ^ 2) = (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogY) := pow_two q11EdgeS002G006082P06LogY
  have hBridge39 : (q11EdgeS002G006082P06LogY ^ 2) = N3.frac (282478248418796171361) (4762067396552722334675041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4762067396552722334675041 - (282478248418796171361 : Int) * 1) * (4762067396552722334675041 : Int) = (4761784918304303538503680 : Int) * 1 * 4762067396552722334675041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2)) = N3.frac (4761784918304303538503680) (4762067396552722334675041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25449015975566459882861939773481371120045873938049004121820798736695712388368035109009454821199232636066461763221003599652199284293175087716311105318431012517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4762067396552722334675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25447506380498157412339706279622242073005289670778975537039735331427563540348108374917406120480801810809141232925517030524348085345377894022238047780021238497280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4761784918304303538503680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 4762067396552722334675041 * (25447506380498157412339706279622242073005289670778975537039735331427563540348108374917406120480801810809141232925517030524348085345377894022238047780021238497280 : Int) = (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 25449015975566459882861939773481371120045873938049004121820798736695712388368035109009454821199232636066461763221003599652199284293175087716311105318431012517361 * (4761784918304303538503680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))) = N3.frac (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191) (25447506380498157412339706279622242073005289670778975537039735331427563540348108374917406120480801810809141232925517030524348085345377894022238047780021238497280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25447506380498157412339706279622242073005289670778975537039735331427563540348108374917406120480801810809141232925517030524348085345377894022238047780021238497280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * (12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 : Int) = (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 1 * 25447506380498157412339706279622242073005289670778975537039735331427563540348108374917406120480801810809141232925517030524348085345377894022238047780021238497280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2)))) = N3.frac (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191) (12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541352269273 : Int) * 1099511627776 - (1082704538545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082704538545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082704538545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082704538545 : Int) = (1 : Int) * 1099511627776 * (1082704538545 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) / q11EdgeS002G006082P06LogDown) = N3.frac (1) (1082704538545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31693449223223471436366241196874779961919771320830610079119302288091885977178414302414698282216341658928998085778094759971715230312908904 : Int) * 12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 - (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585) * (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) = (-2155962693145553862504374017972468460313647197318756286751577244077333862595967923874303162314100520272737941716133210803569521453807723217885326996283669868197 : Int) * 2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 * 12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) = N3.frac (-2155962693145553862504374017972468460313647197318756286751577244077333862595967923874303162314100520272737941716133210803569521453807723217885326996283669868197) (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2155962693145553862504374017972468460313647197318756286751577244077333862595967923874303162314100520272737941716133210803569521453807723217885326996283669868197 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040) * (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Int) = (9046345468181017652104120732624445675497107492612279052580272067050475860971554865593564457925769009744485148287381885837072908412535812664453255517909172148047829252600718443 : Int) * 139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogK : Rat) * L2.lo)) = N3.frac (9046345468181017652104120732624445675497107492612279052580272067050475860971554865593564457925769009744485148287381885837072908412535812664453255517909172148047829252600718443) (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31693449223223471436366241196874779961919771320830610079119302288091885977178414302414698282216341658928998085778094759971715230312908904 : Int) * 12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 + (8538912739106075096051100286894573881250187157717409380392718597716583032140450990030395730465421900438010740379560527875294738418191 : Int) * 2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585) * (27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008 : Int) = (-431192538629110772500874766023277639995999016838909995014190371314643278562592311046898802509854762636563232209485428112857542363514286973510742747959884933599 : Int) * 2057482671850843840716404498570680682067048335925820405561108029406307320454337134544697620828563148486945545715720311277472706601503885585 * 12723753190249078706169853139811121036502644835389487768519867665713781770174054187458703060240400905404570616462758515262174042672688947011119023890010619248640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) = N3.frac (-431192538629110772500874766023277639995999016838909995014190371314643278562592311046898802509854762636563232209485428112857542363514286973510742747959884933599) (27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082704538545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-431192538629110772500874766023277639995999016838909995014190371314643278562592311046898802509854762636563232209485428112857542363514286973510742747959884933599 : Int) * 1082704538545 + (1 : Int) * 27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008) * (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) = (-2155962693016283798410223260631515195625166616644386646602067807767117514410063690274833836395998155942420280520107764081078325394426324831277599556419298267483 : Int) * 27992257018547973153573676907584466280305818637856873090743708864570319894382919212409146732528881991890055356218068733576782893879915683424461852558023362347008 * 1082704538545 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) / q11EdgeS002G006082P06LogDown)) = N3.frac (-2155962693016283798410223260631515195625166616644386646602067807767117514410063690274833836395998155942420280520107764081078325394426324831277599556419298267483) (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2155962693016283798410223260631515195625166616644386646602067807767117514410063690274833836395998155942420280520107764081078325394426324831277599556419298267483 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040) * (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Int) = (9046345468193345806118146615577488004375162012762682263368144241265745017774649994408483064244244443131513212524849637977303227706556631570711995171426318260283500225690901397 : Int) * 139961285092739865767868384537922331401529093189284365453718544322851599471914596062045733662644409959450276781090343667883914469399578417122309262790116811735040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) / q11EdgeS002G006082P06LogDown)) + ((q11EdgeS002G006082P06LogK : Rat) * L2.hi)) = N3.frac (9046345468193345806118146615577488004375162012762682263368144241265745017774649994408483064244244443131513212524849637977303227706556631570711995171426318260283500225690901397) (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745186515075 : Int) * 13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 ≤ (9046345468181017652104120732624445675497107492612279052580272067050475860971554865593564457925769009744485148287381885837072908412535812664453255517909172148047829252600718443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813990996621498039748999862670871628896017306634818472610154158874163341538243696692473185822722609154231354039126006999977035217455042871618923015858402230325416649994272768 rfl
  have hInt115 : (9046345468181017652104120732624445675497107492612279052580272067050475860971554865593564457925769009744485148287381885837072908412535812664453255517909172148047829252600718443 : Int) * 1099511627776 < ((745186515075 : Int)+1) * 13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12533757291794397972353926824371587039004935336691403513561429429044270751166013892842833140341943562820930845085243010399230506191043570211487047632918301769674583350005727231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogK : Rat) * L2.lo))) = N3.frac (745186515075) 1099511627776 := root129_rdn_cert (745186515075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745186515077 : Int)-1) * 13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 < (9046345468193345806118146615577488004375162012762682263368144241265745017774649994408483064244244443131513212524849637977303227706556631570711995171426318260283500225690901397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021191395640428928341293971768070215639491299418774197285416601493838647101544773333409285696340349911529518927103172117819233462019220453348517757354280384266369248182403071 rfl
  have hInt119 : (9046345468193345806118146615577488004375162012762682263368144241265745017774649994408483064244244443131513212524849637977303227706556631570711995171426318260283500225690901397 : Int) * 1099511627776 ≤ (745186515077 : Int) * 13347748288415896012102926687042458667900952643326221986171583587918434092704257589535306326164666171975162199124369017399207541408498613083105970648776704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12326556892775467083761632715274388452261461343907447788886166986424595445602712816201897040468325822063632680197265845281388307946479392629757452891422423615733630751817596928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) / q11EdgeS002G006082P06LogDown)) + ((q11EdgeS002G006082P06LogK : Rat) * L2.hi))) = N3.frac (745186515077) 1099511627776 := root129_rup_cert (745186515077 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P06LogPositive.lo = N3.frac (745186515075) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082P06LogPositive.hi = N3.frac (745186515077) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745186515075 : Int) * 1099511627776 = (745186515075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogK : Rat) * L2.lo))) = q11EdgeS002G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745186515077 : Int) * 1099511627776 = (745186515077 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P06LogY * q11EdgeS002G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P06LogY) * q11EdgeS002G006082P06LogP6) / ((1 : Rat) - (q11EdgeS002G006082P06LogY ^ 2))))) + ((q11EdgeS002G006082P06LogUp - q11EdgeS002G006082P06LogDown) / q11EdgeS002G006082P06LogDown)) + ((q11EdgeS002G006082P06LogK : Rat) * L2.hi))) = q11EdgeS002G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P06LogValue : QI := ⟨((745186515075 : Rat) / 1099511627776), ((745186515077 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P06LogValue_exact : logI q11EdgeS002G006082P06LogArgument = q11EdgeS002G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P06LogArgument q11EdgeS002G006082P06LogK q11EdgeS002G006082P06LogPositive q11EdgeS002G006082P06LogValue q11EdgeS002G006082P06LogK_exact q11EdgeS002G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06LogArgument = N3.frac (3104460616536831191360457662706164319452961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (3104460616536831191360457662706164319452961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3104460616536831191360457662706164319452960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P06LogPositive.lo = N3.frac (745186515075) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P06LogPositive.hi = N3.frac (745186515077) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P06LogValue.lo = N3.frac (745186515075) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P06LogValue.hi = N3.frac (745186515077) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745186515075 : Int) * 1099511627776 = (745186515075 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P06LogPositive.lo = q11EdgeS002G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745186515077 : Int) * 1099511627776 = (745186515077 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P06LogPositive.hi = q11EdgeS002G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P06AtanMagnitude : Rat := ((583884320419179551323 : Rat) / 63396915325000000000)
def q11EdgeS002G006082P06AtanReduced : Rat := ((63396915325000000000 : Rat) / 583884320419179551323)
def q11EdgeS002G006082P06AtanRatio : Rat := ((63396915325000000000 : Rat) / 583884320419179551323)
def q11EdgeS002G006082P06AtanDown : Rat := ((119382629619 : Rat) / 1099511627776)
def q11EdgeS002G006082P06AtanUp : Rat := ((29845657405 : Rat) / 274877906944)
def q11EdgeS002G006082P06AtanIndex : Nat := 0
theorem q11EdgeS002G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P06AtanArgument = q11EdgeS002G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P06AtanArgument = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (0 : Int) * 63396915325000000000 ≤ (583884320419179551323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583884320419179551323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P06AtanMagnitude = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (583884320419179551323 : Int) * 63396915325000000000 = (583884320419179551323 : Int) * 63396915325000000000 := rfl
  have hBridge11 : q11EdgeS002G006082P06AtanArgument = q11EdgeS002G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P06AtanMagnitude = q11EdgeS002G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P06AtanMagnitude = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (1 : Int) * 63396915325000000000 < (583884320419179551323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520487405094179551322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63396915325000000000 * (583884320419179551323 : Int) = (63396915325000000000 : Int) * 1 * (583884320419179551323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P06AtanMagnitude) = N3.frac (63396915325000000000) (583884320419179551323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P06AtanReduced = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hInt14 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63396915325000000000 : Int) * 583884320419179551323 = (63396915325000000000 : Int) * 583884320419179551323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P06AtanMagnitude) = q11EdgeS002G006082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P06AtanIndex_exact : atIdx q11EdgeS002G006082P06AtanReduced = q11EdgeS002G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P06AtanReduced = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (583884320419179551323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583884320419179551322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63396915325000000000 : Int) * 8 < (1 : Int) * 583884320419179551323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76708997819179551322 rfl
  have hBridge13 : q11EdgeS002G006082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P06AtanIndex]
theorem q11EdgeS002G006082P06AtanRatio_exact : (q11EdgeS002G006082P06AtanReduced - (q11EdgeS002G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P06AtanReduced * ((q11EdgeS002G006082P06AtanIndex : Rat) / 4)) = q11EdgeS002G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P06AtanReduced = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63396915325000000000 : Int) * 1 - (0 : Int) * 583884320419179551323) * (583884320419179551323 : Int) = (63396915325000000000 : Int) * 583884320419179551323 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P06AtanReduced - ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (63396915325000000000) (583884320419179551323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63396915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 583884320419179551323 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P06AtanReduced * ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P06AtanReduced * ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63396915325000000000 : Int) * 1 * (583884320419179551323 : Int) = (63396915325000000000 : Int) * 583884320419179551323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P06AtanReduced - ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P06AtanReduced * ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63396915325000000000) (583884320419179551323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P06AtanRatio = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hInt35 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (583884320419179551323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63396915325000000000 : Int) * 583884320419179551323 = (63396915325000000000 : Int) * 583884320419179551323 := rfl
  have hBridge38 : ((q11EdgeS002G006082P06AtanReduced - ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P06AtanReduced * ((q11EdgeS002G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P06AtanDown_exact : rdn q11EdgeS002G006082P06AtanRatio = q11EdgeS002G006082P06AtanDown := by
  have hBridge1 : q11EdgeS002G006082P06AtanRatio = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hInt2 : 0 < (583884320419179551323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119382629619 : Int) * 583884320419179551323 ≤ (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23558867747689564063 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 < ((119382629619 : Int)+1) * 583884320419179551323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560325452671489987259 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P06AtanRatio) = N3.frac (119382629619) 1099511627776 := root129_rdn_cert (119382629619 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119382629619 : Int) * 1099511627776 = (119382629619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P06AtanRatio) = q11EdgeS002G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P06AtanUp_exact : rup q11EdgeS002G006082P06AtanRatio = q11EdgeS002G006082P06AtanUp := by
  have hBridge1 : q11EdgeS002G006082P06AtanRatio = N3.frac (63396915325000000000) (583884320419179551323) := rfl
  have hInt2 : 0 < (583884320419179551323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119382629620 : Int)-1) * 583884320419179551323 < (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23558867747689564062 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 ≤ (119382629620 : Int) * 583884320419179551323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560325452671489987260 rfl
  have hBridge5 : (rup q11EdgeS002G006082P06AtanRatio) = N3.frac (119382629620) 1099511627776 := root129_rup_cert (119382629620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P06AtanUp = N3.frac (29845657405) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119382629620 : Int) * 274877906944 = (29845657405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P06AtanRatio) = q11EdgeS002G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P06AtanH0 : Rat := ((90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G006082P06AtanH1 : Rat := ((74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G006082P06AtanH2 : Rat := ((12264727054441705076743704851177456445170921210899701771778066081425439807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G006082P06AtanH3 : Rat := ((1448229891083878016644345997722297069874263558725 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G006082P06AtanH4 : Rat := ((1197264918678926808818317 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P06AtanP1 : Rat := ((14252212254747336085161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082P06AtanP2 : Rat := ((203125554154370145538134494749971769444395921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082P06AtanP3 : Rat := ((2894988512171257852328249554801849563571018926595658861670657028281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082P06AtanP4 : Rat := ((41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082P06AtanP5 : Rat := ((588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082P06AtanP6 : Rat := ((8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082P06AtanH6_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 6 0 = q11EdgeS002G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P06AtanH5_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 5 1 = q11EdgeS002G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14252212254747336085161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH6)) = q11EdgeS002G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 5 0 q11EdgeS002G006082P06AtanH6 q11EdgeS002G006082P06AtanH5 q11EdgeS002G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02d525fcbce4b932 : q11EdgeS002G006082P06AtanH4 = N3.frac (1197264918678926808818317) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanH4_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 4 2 = q11EdgeS002G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH4 = N3.frac (1197264918678926808818317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02d525fcbce4b932
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-14252212254747336085161 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1295655659522485098651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH5) = N3.frac (-1295655659522485098651) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1295655659522485098651 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1197264918678926808818317 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH5)) = N3.frac (1197264918678926808818317) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1197264918678926808818317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1197264918678926808818317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH5)) = q11EdgeS002G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 4 1 q11EdgeS002G006082P06AtanH5 q11EdgeS002G006082P06AtanH4 q11EdgeS002G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_89f3832223df9312 : q11EdgeS002G006082P06AtanH3 = N3.frac (1448229891083878016644345997722297069874263558725) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanH3_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 3 3 = q11EdgeS002G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH3 = N3.frac (1448229891083878016644345997722297069874263558725) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89f3832223df9312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH4 = N3.frac (1197264918678926808818317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02d525fcbce4b932
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-14252212254747336085161 : Int) * (1197264918678926808818317 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1895963749574985937048404999140849968809854893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH4) = N3.frac (-1895963749574985937048404999140849968809854893) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1895963749574985937048404999140849968809854893 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1448229891083878016644345997722297069874263558725 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH4)) = N3.frac (1448229891083878016644345997722297069874263558725) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1448229891083878016644345997722297069874263558725 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1448229891083878016644345997722297069874263558725 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH4)) = q11EdgeS002G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 3 2 q11EdgeS002G006082P06AtanH4 q11EdgeS002G006082P06AtanH3 q11EdgeS002G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45ed4525d3c12ae6 : q11EdgeS002G006082P06AtanH2 = N3.frac (12264727054441705076743704851177456445170921210899701771778066081425439807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanH2_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 2 4 = q11EdgeS002G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH2 = N3.frac (12264727054441705076743704851177456445170921210899701771778066081425439807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ed4525d3c12ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH3 = N3.frac (1448229891083878016644345997722297069874263558725) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89f3832223df9312
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-14252212254747336085161 : Int) * (1448229891083878016644345997722297069874263558725 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-20640479801397046067875530804594633124293213445926187014635465524579725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH3) = N3.frac (-20640479801397046067875530804594633124293213445926187014635465524579725) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-20640479801397046067875530804594633124293213445926187014635465524579725 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12264727054441705076743704851177456445170921210899701771778066081425439807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH3)) = N3.frac (12264727054441705076743704851177456445170921210899701771778066081425439807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12264727054441705076743704851177456445170921210899701771778066081425439807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12264727054441705076743704851177456445170921210899701771778066081425439807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH3)) = q11EdgeS002G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 2 3 q11EdgeS002G006082P06AtanH3 q11EdgeS002G006082P06AtanH2 q11EdgeS002G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1081b3aba9b91beb : q11EdgeS002G006082P06AtanH1 = N3.frac (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanH1_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 1 5 = q11EdgeS002G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH1 = N3.frac (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1081b3aba9b91beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH2 = N3.frac (12264727054441705076743704851177456445170921210899701771778066081425439807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ed4525d3c12ae6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-14252212254747336085161 : Int) * (12264727054441705076743704851177456445170921210899701771778066081425439807 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-174799493226445267325855307485853970525646486827484871857950625538856450384084843021876031403927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH2) = N3.frac (-174799493226445267325855307485853970525646486827484871857950625538856450384084843021876031403927) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-174799493226445267325855307485853970525646486827484871857950625538856450384084843021876031403927 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH2)) = N3.frac (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH2)) = q11EdgeS002G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 1 4 q11EdgeS002G006082P06AtanH2 q11EdgeS002G006082P06AtanH1 q11EdgeS002G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34c504d2af15e687 : q11EdgeS002G006082P06AtanH0 = N3.frac (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanH0_exact : hsum (-q11EdgeS002G006082P06AtanDown ^ 2) 0 6 = q11EdgeS002G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge8 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (-14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P06AtanH0 = N3.frac (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34c504d2af15e687
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P06AtanH1 = N3.frac (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1081b3aba9b91beb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-14252212254747336085161 : Int) * (74235147777552517081848193793476762099517718822000392332572604397161121051170164721738044948568379 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-352671694296071151601295185447062087674368326937240049155228617846181634523945716438296333485058757456111069984458574673 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH1) = N3.frac (-352671694296071151601295185447062087674368326937240049155228617846181634523945716438296333485058757456111069984458574673) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-352671694296071151601295185447062087674368326937240049155228617846181634523945716438296333485058757456111069984458574673 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH1)) = N3.frac (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P06AtanDown ^ 2)) * q11EdgeS002G006082P06AtanH1)) = q11EdgeS002G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P06AtanDown ^ 2) 0 5 q11EdgeS002G006082P06AtanH1 q11EdgeS002G006082P06AtanH0 q11EdgeS002G006082P06AtanH1_exact hBridge33
theorem q11EdgeS002G006082P06AtanP0_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2c798742c77ad37 : q11EdgeS002G006082P06AtanP1 = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP1_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP1 = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2c798742c77ad37
  have hBridge2 : q11EdgeS002G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP0 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14252212254747336085161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14252212254747336085161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP0 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 0 q11EdgeS002G006082P06AtanP0 q11EdgeS002G006082P06AtanP1 q11EdgeS002G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dbbd33336f0aa80 : q11EdgeS002G006082P06AtanP2 = N3.frac (203125554154370145538134494749971769444395921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP2_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP2 = N3.frac (203125554154370145538134494749971769444395921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dbbd33336f0aa80
  have hBridge2 : q11EdgeS002G006082P06AtanP1 = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2c798742c77ad37
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14252212254747336085161 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (203125554154370145538134494749971769444395921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP1 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (203125554154370145538134494749971769444395921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203125554154370145538134494749971769444395921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (203125554154370145538134494749971769444395921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP1 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 1 q11EdgeS002G006082P06AtanP1 q11EdgeS002G006082P06AtanP2 q11EdgeS002G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba76e72e9b3fbdc2 : q11EdgeS002G006082P06AtanP3 = N3.frac (2894988512171257852328249554801849563571018926595658861670657028281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP3_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP3 = N3.frac (2894988512171257852328249554801849563571018926595658861670657028281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba76e72e9b3fbdc2
  have hBridge2 : q11EdgeS002G006082P06AtanP2 = N3.frac (203125554154370145538134494749971769444395921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dbbd33336f0aa80
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203125554154370145538134494749971769444395921 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2894988512171257852328249554801849563571018926595658861670657028281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP2 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (2894988512171257852328249554801849563571018926595658861670657028281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2894988512171257852328249554801849563571018926595658861670657028281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2894988512171257852328249554801849563571018926595658861670657028281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP2 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 2 q11EdgeS002G006082P06AtanP2 q11EdgeS002G006082P06AtanP3 q11EdgeS002G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4dcc9df7a1eec627 : q11EdgeS002G006082P06AtanP4 = N3.frac (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP4_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP4 = N3.frac (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dcc9df7a1eec627
  have hBridge2 : q11EdgeS002G006082P06AtanP3 = N3.frac (2894988512171257852328249554801849563571018926595658861670657028281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba76e72e9b3fbdc2
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2894988512171257852328249554801849563571018926595658861670657028281 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP3 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP3 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 3 q11EdgeS002G006082P06AtanP3 q11EdgeS002G006082P06AtanP4 q11EdgeS002G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c208d23de6833c01 : q11EdgeS002G006082P06AtanP5 = N3.frac (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP5_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP5 = N3.frac (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c208d23de6833c01
  have hBridge2 : q11EdgeS002G006082P06AtanP4 = N3.frac (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dcc9df7a1eec627
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41259990750519958690818536578661039563204883326813797415304065129556099214996232601438241 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP4 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP4 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 4 q11EdgeS002G006082P06AtanP4 q11EdgeS002G006082P06AtanP5 q11EdgeS002G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c36558e9545c671e : q11EdgeS002G006082P06AtanP6 = N3.frac (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanP6_exact : (q11EdgeS002G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P06AtanP6 = N3.frac (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c36558e9545c671e
  have hBridge2 : q11EdgeS002G006082P06AtanP5 = N3.frac (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c208d23de6833c01
  have hBridge3 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119382629619 : Int) * (119382629619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14252212254747336085161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P06AtanDown ^ 2) = (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanDown) := pow_two q11EdgeS002G006082P06AtanDown
  have hBridge10 : (q11EdgeS002G006082P06AtanDown ^ 2) = N3.frac (14252212254747336085161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588046145805322292086130400469931866896435065901415965226688909275427015314780514307117786140127827847058041801 : Int) * (14252212254747336085161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P06AtanP5 * (q11EdgeS002G006082P06AtanDown ^ 2)) = N3.frac (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P06AtanP5 * (q11EdgeS002G006082P06AtanDown ^ 2)) = q11EdgeS002G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P06AtanDown ^ 2) 5 q11EdgeS002G006082P06AtanP5 q11EdgeS002G006082P06AtanP6 q11EdgeS002G006082P06AtanP5_exact hBridge19
def q11EdgeS002G006082P06AtanSeries : QI := ⟨((168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Rat) / (455 * 2 ^ 520)), ((168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G006082P06AtanShifted : QI := ⟨((168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Rat) / (455 * 2 ^ 520)), ((168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G006082P06AtanPositive : QI := ⟨((43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Rat) / (8678436279296875 * 2 ^ 520)), ((43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G006082P06AtanValue : QI := ⟨((1608192045845 : Rat) / 1099511627776), ((1608192045847 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e974f1efe37be7a : q11EdgeS002G006082P06AtanSeries.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91a0975b2c0e4013 : q11EdgeS002G006082P06AtanSeries.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanSeries_exact : atser q11EdgeS002G006082P06AtanRatio = q11EdgeS002G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P06AtanRatio q11EdgeS002G006082P06AtanDown q11EdgeS002G006082P06AtanUp q11EdgeS002G006082P06AtanH0 q11EdgeS002G006082P06AtanP6 q11EdgeS002G006082P06AtanSeries
    q11EdgeS002G006082P06AtanDown_exact q11EdgeS002G006082P06AtanUp_exact q11EdgeS002G006082P06AtanH0_exact q11EdgeS002G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06AtanDown = N3.frac (119382629619) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P06AtanUp = N3.frac (29845657405) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082P06AtanH0 = N3.frac (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34c504d2af15e687
  have hBridge7 : q11EdgeS002G006082P06AtanP6 = N3.frac (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c36558e9545c671e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119382629619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119382629619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (119382629619 : Int) * (90026074038745729486355875834658353513865334422085582899917848861076485136065496095599291031319765342800499949061703693487 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (10747549453020252878587590638793370700950152400355414556860612496109115010629265939306420777031036074673544653626861738616682823591453 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) = N3.frac (10747549453020252878587590638793370700950152400355414556860612496109115010629265939306420777031036074673544653626861738616682823591453) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119382629619 : Int) * (8380958485603553174189479080425022377239016831254240088732860809640272966124275240050253292709928745899519417036791345464702033814961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) = N3.frac (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat)) = N3.frac (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((10747549453020252878587590638793370700950152400355414556860612496109115010629265939306420777031036074673544653626861738616682823591453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) - ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat))) = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((10747549453020252878587590638793370700950152400355414556860612496109115010629265939306420777031036074673544653626861738616682823591453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1000540862739024132264634371584929159561712442201331967736496817071565172140872884907731703790724616275603491554202059691797198341127502643929859 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (168908870407471511838540270425204139037318682982690397511104768518769871479671737202391003440001808892047830382374809058377550447736219775440932508862956423529 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) + ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat))) = N3.frac (168908870407471511838540270425204139037318682982690397511104768518769871479671737202391003440001808892047830382374809058377550447736219775440932508862956423529) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29845657405 : Int) * 1099511627776 - (119382629619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082P06AtanUp - q11EdgeS002G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((168908870407471511838540270425204139037318682982690397511104768518769871479671737202391003440001808892047830382374809058377550447736219775440932508862956423529 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) + ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P06AtanUp - q11EdgeS002G006082P06AtanDown)) = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P06AtanSeries.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e974f1efe37be7a
  have hBridge52 : q11EdgeS002G006082P06AtanSeries.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a0975b2c0e4013
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) - ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat))) = q11EdgeS002G006082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanH0) + ((q11EdgeS002G006082P06AtanDown * q11EdgeS002G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P06AtanUp - q11EdgeS002G006082P06AtanDown)) = q11EdgeS002G006082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f67bdce6ff962eed : q11EdgeS002G006082P06AtanShifted.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63438e1ed3424c79 : q11EdgeS002G006082P06AtanShifted.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanShifted_exact : atanS q11EdgeS002G006082P06AtanReduced = q11EdgeS002G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P06AtanReduced q11EdgeS002G006082P06AtanRatio q11EdgeS002G006082P06AtanIndex q11EdgeS002G006082P06AtanSeries q11EdgeS002G006082P06AtanShifted
    q11EdgeS002G006082P06AtanIndex_exact q11EdgeS002G006082P06AtanRatio_exact q11EdgeS002G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06AtanSeries.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e974f1efe37be7a
  have hBridge5 : q11EdgeS002G006082P06AtanSeries.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a0975b2c0e4013
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P06AtanSeries.lo) = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P06AtanSeries.hi) = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P06AtanShifted.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f67bdce6ff962eed
  have hBridge17 : q11EdgeS002G006082P06AtanShifted.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63438e1ed3424c79
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P06AtanSeries.lo) = q11EdgeS002G006082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P06AtanSeries.hi) = q11EdgeS002G006082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0bf4ec3511a783a1 : q11EdgeS002G006082P06AtanPositive.lo = N3.frac (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fd497529421b40a : q11EdgeS002G006082P06AtanPositive.hi = N3.frac (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P06AtanPositive_exact : atanP q11EdgeS002G006082P06AtanMagnitude = q11EdgeS002G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P06AtanMagnitude q11EdgeS002G006082P06AtanReduced q11EdgeS002G006082P06AtanShifted q11EdgeS002G006082P06AtanPositive
    q11EdgeS002G006082P06AtanReduced_exact q11EdgeS002G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06AtanMagnitude = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (1 : Int) * 63396915325000000000 < (583884320419179551323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520487405094179551322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P06AtanShifted.lo = N3.frac (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f67bdce6ff962eed
  have hBridge24 : q11EdgeS002G006082P06AtanShifted.hi = N3.frac (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63438e1ed3424c79
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (168908870408891907428934046890482765776874573651806009666017330392410787896301281343553996797156548168941719229252530312037790461153648604375008678677318453609 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P06AtanShifted.hi) = N3.frac (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (168908870407401473978148538735945614631307737941521077640150675281028316702476727640341142338058267672782479659235516813968756303557793971557053583677881333399 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P06AtanShifted.lo) = N3.frac (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P06AtanPositive.lo = N3.frac (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf4ec3511a783a1
  have hBridge46 : q11EdgeS002G006082P06AtanPositive.hi = N3.frac (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fd497529421b40a
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P06AtanShifted.hi) = q11EdgeS002G006082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P06AtanShifted.lo) = q11EdgeS002G006082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P06AtanValue_exact : atanI q11EdgeS002G006082P06AtanArgument = q11EdgeS002G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P06AtanArgument q11EdgeS002G006082P06AtanMagnitude q11EdgeS002G006082P06AtanPositive q11EdgeS002G006082P06AtanValue
    q11EdgeS002G006082P06AtanMagnitude_exact q11EdgeS002G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06AtanArgument = N3.frac (583884320419179551323) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (0 : Int) * 63396915325000000000 ≤ (583884320419179551323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583884320419179551323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P06AtanPositive.lo = N3.frac (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf4ec3511a783a1
  have hBridge10 : q11EdgeS002G006082P06AtanPositive.hi = N3.frac (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fd497529421b40a
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1608192045845 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22840987091727317529227867413596239790804057041283869762352980749654443671455891257348315590766792053957333749584429232998585348176196280232038677525218582627401502522605568 rfl
  have hInt13 : (43568971451295340461532300867633258301671690243708686302011986299164510794154070911570340979072315047678264693304360045298424892742432335150914546479779428384703324429781243 : Int) * 1099511627776 < ((1608192045845 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6946867440127573487892158827534912494367385577708019821944970700020373875826647192089442249398935776115735075976367413185291686391360796553250923538103017372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P06AtanPositive.lo) = N3.frac (1608192045845) 1099511627776 := root129_rdn_cert (1608192045845 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1608192045847 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24309787645450188606519145499046495620357011764252030285704517035562633445246682290421487621027561025469091039305464950579486245327821721749337140368226135210893466849509375 rfl
  have hInt17 : (43568971451323768223727777695119977808819646097537879737881406117380748455458749940806875285221094234984643080016804695077853540962564478340062140099109163235525829564004101 : Int) * 1099511627776 ≤ (1608192045847 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5478066886404702410600880742084656664814430854739859298593434414112184102035856159016270219138166804603977786255331695604390789239735355035952460695095464789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G006082P06AtanPositive.hi) = N3.frac (1608192045847) 1099511627776 := root129_rup_cert (1608192045847 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P06AtanValue.lo = N3.frac (1608192045845) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082P06AtanValue.hi = N3.frac (1608192045847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608192045845 : Int) * 1099511627776 = (1608192045845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P06AtanPositive.lo) = q11EdgeS002G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608192045847 : Int) * 1099511627776 = (1608192045847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P06AtanPositive.hi) = q11EdgeS002G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P06 : EV := ⟨⟨((-96319339251 : Rat) / 137438953472), ((-770554714005 : Rat) / 1099511627776)⟩, ⟨((745186515075 : Rat) / 2199023255552), ((745186515077 : Rat) / 2199023255552)⟩, ⟨((1608192045845 : Rat) / 1099511627776), ((1608192045847 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082P06AtU_exact : edge q11EdgeS002G006082P06U q11EdgeS002G006082Y = q11EdgeS002G006082P06 := by
  refine q11Edge082_exact q11EdgeS002G006082P06U q11EdgeS002G006082Y q11EdgeS002G006082P06LogArgument q11EdgeS002G006082P06AtanArgument q11EdgeS002G006082P06LogValue q11EdgeS002G006082P06AtanValue q11EdgeS002G006082P06
    q11EdgeS002G006082P06LogArgument_exact q11EdgeS002G006082P06AtanArgument_exact q11EdgeS002G006082P06LogValue_exact q11EdgeS002G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P06U = N3.frac (1751652961257538653969) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (1751652961257538653969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751652961257538653969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P06LogValue.lo = N3.frac (745186515075) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P06LogValue.hi = N3.frac (745186515077) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (745186515075 : Int) * (2199023255552 : Int) = (745186515075 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) = N3.frac (745186515075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745186515077 : Int) * (2199023255552 : Int) = (745186515077 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) = N3.frac (745186515077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P06AtanValue.lo = N3.frac (1608192045845) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082P06AtanValue.hi = N3.frac (1608192045847) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((745186515075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453836740477 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1453836740477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1751652961257538653969 : Int) * (-1453836740477 : Int) * (2760913729323987151144678850560000 : Int) = (-2546617431641544759630124959003213 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2546617431641544759630124959003213) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1608192045845 : Int) * (4313927702068729923663560704 : Int) = (955822640219756091324609375 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.lo) = N3.frac (955822640219756091324609375) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2546617431641544759630124959003213 : Int) * 4313927702068729923663560704 + (955822640219756091324609375 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (-1934890941900900861182374959003213 : Int) * 2760913729323987151144678850560000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.lo)) = N3.frac (-1934890941900900861182374959003213) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745186515077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453836740475 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1453836740475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110436549172959486045787154022400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1751652961257538653969 : Int) * (-1453836740475 : Int) * (110436549172959486045787154022400 : Int) = (-101864697265521658148304395267811 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-101864697265521658148304395267811) (110436549172959486045787154022400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1608192045847 : Int) * (4313927702068729923663560704 : Int) = (955822640220944783486953125 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.hi) = N3.frac (955822640220944783486953125) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110436549172959486045787154022400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110436549172959486045787154022400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101864697265521658148304395267811 : Int) * 4313927702068729923663560704 + (955822640220944783486953125 : Int) * 110436549172959486045787154022400) * (110436549172959486045787154022400 : Int) = (-77395637675865471691038395267811 : Int) * 110436549172959486045787154022400 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.hi)) = N3.frac (-77395637675865471691038395267811) (110436549172959486045787154022400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-770554714008 : Int) * 2760913729323987151144678850560000 ≤ (-1934890941900900861182374959003213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508292865121378349062978600435712 rfl
  have hInt80 : (-1934890941900900861182374959003213 : Int) * 1099511627776 < ((-770554714008 : Int)+1) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252620864202608802081700250124287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.lo))) = N3.frac (-770554714008) 1099511627776 := root129_rdn_cert (-770554714008 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110436549172959486045787154022400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-770554714005 : Int)-1) * 110436549172959486045787154022400 < (-77395637675865471691038395267811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26994350028594956253336451416063 rfl
  have hInt84 : (-77395637675865471691038395267811 : Int) * 1099511627776 ≤ (-770554714005 : Int) * 110436549172959486045787154022400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83442199144364529792450702606336 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.hi))) = N3.frac (-770554714005) 1099511627776 := root129_rup_cert (-770554714005 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P06.g.lo = N3.frac (-96319339251) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-770554714008 : Int) * 137438953472 = (-96319339251 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.lo))) = q11EdgeS002G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P06.g.hi = N3.frac (-770554714005) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-770554714005 : Int) * 1099511627776 = (-770554714005 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P06AtanValue.hi))) = q11EdgeS002G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P06.l.lo = N3.frac (745186515075) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745186515075 : Int) * 2199023255552 = (745186515075 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.lo) = q11EdgeS002G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P06.l.hi = N3.frac (745186515077) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745186515077 : Int) * 2199023255552 = (745186515077 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P06LogValue.hi) = q11EdgeS002G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P06.a.lo = N3.frac (1608192045845) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1608192045845 : Int) * 1099511627776 = (1608192045845 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082P06AtanValue.lo = q11EdgeS002G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P06.a.hi = N3.frac (1608192045847) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1608192045847 : Int) * 1099511627776 = (1608192045847 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082P06AtanValue.hi = q11EdgeS002G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P06_exact : edge (q11EdgeS002G006082X - pinnedEdge 6) q11EdgeS002G006082Y = q11EdgeS002G006082P06 := by
  rw [q11EdgeS002G006082P06U_exact]
  exact q11EdgeS002G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
