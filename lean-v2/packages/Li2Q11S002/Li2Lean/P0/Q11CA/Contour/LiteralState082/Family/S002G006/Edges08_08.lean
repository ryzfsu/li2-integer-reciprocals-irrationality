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
def q11EdgeS002G006082P08U : Rat := ((1437773410148500802719 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082P08LogArgument : Rat := ((2103364898784576089748745291988187357792961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082P08AtanArgument : Rat := ((1437773410148500802719 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082P08U_exact : q11EdgeS002G006082X - pinnedEdge 8 = q11EdgeS002G006082P08U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (40 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (1437773410148500802719 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 8) = N3.frac (1437773410148500802719) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P08U = N3.frac (1437773410148500802719) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1437773410148500802719 : Int) * 1255518204436151405000 = (1437773410148500802719 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 8) = q11EdgeS002G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P08LogArgument_exact : q11EdgeS002G006082P08U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P08LogArgument := by
  have hBridge1 : q11EdgeS002G006082P08U = N3.frac (1437773410148500802719) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1437773410148500802719 : Int) * (1437773410148500802719 : Int) * (1576325961670577673545581288083474025000000 : Int) = (2067192378930049111048120291988187357792961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082P08U * q11EdgeS002G006082P08U) = N3.frac (2067192378930049111048120291988187357792961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08U ^ 2) = (q11EdgeS002G006082P08U * q11EdgeS002G006082P08U) := pow_two q11EdgeS002G006082P08U
  have hBridge8 : (q11EdgeS002G006082P08U ^ 2) = N3.frac (2067192378930049111048120291988187357792961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2067192378930049111048120291988187357792961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P08U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P08LogArgument = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 = (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P08U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P08AtanArgument_exact : q11EdgeS002G006082P08U / q11EdgeS002G006082Y = q11EdgeS002G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P08U = N3.frac (1437773410148500802719) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1437773410148500802719 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (1437773410148500802719 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P08U / q11EdgeS002G006082Y) = N3.frac (1437773410148500802719) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P08AtanArgument = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437773410148500802719 : Int) * 190190745975000000000 = (1437773410148500802719 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P08U / q11EdgeS002G006082Y) = q11EdgeS002G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P08LogK : Int := 1
def q11EdgeS002G006082P08LogDown : Rat := ((366782350209 : Rat) / 549755813888)
def q11EdgeS002G006082P08LogUp : Rat := ((733564700419 : Rat) / 1099511627776)
def q11EdgeS002G006082P08LogY : Rat := ((-182973463679 : Rat) / 916538164097)
theorem q11EdgeS002G006082P08LogK_exact : logRed q11EdgeS002G006082P08LogArgument = q11EdgeS002G006082P08LogK := by
  have hBridge1 : q11EdgeS002G006082P08LogArgument = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (267491196933775506440618551655013474392641 : Int) * 2103364898784576089748745291988187357792961 + (-356925920174595966711409579967338770433428 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P08LogArgument.num = (2103364898784576089748745291988187357792961 : Int) ∧ q11EdgeS002G006082P08LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (267491196933775506440618551655013474392641) (-356925920174595966711409579967338770433428) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2103364898784576089748745291988187357792961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2103364898784576089748745291988187357792961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2103364898784576089748745291988187357792961 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2103364898784576089748745291988187357792961 : Int) * 1 * (1576325961670577673545581288083474025000000 : Int) = (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P08LogArgument / pow2z (0 : Int)) = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt41 : (4 : Int) * 1576325961670577673545581288083474025000000 < (2103364898784576089748745291988187357792961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4790849671417575063910723630665973378882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2103364898784576089748745291988187357792961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G006082P08LogDown_exact : rdn (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK) = q11EdgeS002G006082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogArgument = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3152651923341155347091162576166948050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2103364898784576089748745291988187357792961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK) = N3.frac (2103364898784576089748745291988187357792961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3152651923341155347091162576166948050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733564700418 : Int) * 3152651923341155347091162576166948050000000 ≤ (2103364898784576089748745291988187357792961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1544616602844519926307940078983783004884736 rfl
  have hInt18 : (2103364898784576089748745291988187357792961 : Int) * 1099511627776 < ((733564700418 : Int)+1) * 3152651923341155347091162576166948050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608035320496635420783222497183165045115263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK)) = N3.frac (733564700418) 1099511627776 := root129_rdn_cert (733564700418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P08LogDown = N3.frac (366782350209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733564700418 : Int) * 549755813888 = (366782350209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK)) = q11EdgeS002G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P08LogUp_exact : rup (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK) = q11EdgeS002G006082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogArgument = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3152651923341155347091162576166948050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2103364898784576089748745291988187357792961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (2103364898784576089748745291988187357792961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK) = N3.frac (2103364898784576089748745291988187357792961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3152651923341155347091162576166948050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733564700419 : Int)-1) * 3152651923341155347091162576166948050000000 < (2103364898784576089748745291988187357792961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544616602844519926307940078983783004884735 rfl
  have hInt18 : (2103364898784576089748745291988187357792961 : Int) * 1099511627776 ≤ (733564700419 : Int) * 3152651923341155347091162576166948050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1608035320496635420783222497183165045115264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK)) = N3.frac (733564700419) 1099511627776 := root129_rup_cert (733564700419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P08LogUp = N3.frac (733564700419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733564700419 : Int) * 1099511627776 = (733564700419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P08LogArgument / pow2z q11EdgeS002G006082P08LogK)) = q11EdgeS002G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P08LogY_exact : logCoordinate q11EdgeS002G006082P08LogDown = q11EdgeS002G006082P08LogY := by
  have hBridge1 : q11EdgeS002G006082P08LogDown = N3.frac (366782350209) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366782350209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182973463679 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P08LogDown - (1 : Rat)) = N3.frac (-182973463679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366782350209 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916538164097 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P08LogDown + (1 : Rat)) = N3.frac (916538164097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182973463679 : Int) * 549755813888 * (916538164097 : Int) = (-182973463679 : Int) * 549755813888 * (916538164097 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P08LogDown - (1 : Rat)) / (q11EdgeS002G006082P08LogDown + (1 : Rat))) = N3.frac (-182973463679) (916538164097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P08LogDown = ((q11EdgeS002G006082P08LogDown - (1 : Rat)) / (q11EdgeS002G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P08LogDown = N3.frac (-182973463679) (916538164097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt23 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182973463679 : Int) * 916538164097 = (-182973463679 : Int) * 916538164097 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P08LogDown = q11EdgeS002G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P08LogH0 : Rat := ((1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372 : Rat) / 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785)
def q11EdgeS002G006082P08LogH1 : Rat := ((589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307 : Rat) / 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865)
def q11EdgeS002G006082P08LogH2 : Rat := ((422874668193509572476421590178519917319915239707769031690095596445964101472 : Rat) / 2054028946216009295335530874033158008383507731538583360197426488732393998985)
def q11EdgeS002G006082P08LogH3 : Rat := ((72097583450752064457645444244473807225403588317935 : Rat) / 489029939434678984916006197970663339475512237975733)
def q11EdgeS002G006082P08LogH4 : Rat := ((9541777864405505288014868 : Rat) / 83164178418383630682715491)
def q11EdgeS002G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P08LogP1 : Rat := ((33479288410690332215041 : Rat) / 840042206246299299825409)
def q11EdgeS002G006082P08LogP2 : Rat := ((1120862752486183990752620116516743413466631681 : Rat) / 705670908275150050383847327518994717857882017281)
def q11EdgeS002G006082P08LogP3 : Rat := ((37525687359285166033412481368117586639126658949424384366886035313921 : Rat) / 592793346671286953920788131034100435319915651237686395439372724020892929)
def q11EdgeS002G006082P08LogP4 : Rat := ((1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761 : Rat) / 497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961)
def q11EdgeS002G006082P08LogP5 : Rat := ((42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201 : Rat) / 418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049)
def q11EdgeS002G006082P08LogP6 : Rat := ((1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241 : Rat) / 351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041)
theorem q11EdgeS002G006082P08LogH6_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 6 0 = q11EdgeS002G006082P08LogH6 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P08LogH5_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 5 1 = q11EdgeS002G006082P08LogH5 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840042206246299299825409 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH6)) = q11EdgeS002G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 5 0 q11EdgeS002G006082P08LogH6 q11EdgeS002G006082P08LogH5 q11EdgeS002G006082P08LogH6_exact hBridge32
theorem q11EdgeS002G006082P08LogH4_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 4 2 = q11EdgeS002G006082P08LogH4 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH4 = N3.frac (9541777864405505288014868) (83164178418383630682715491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9240464268709292298079499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (1 : Int) * (9240464268709292298079499 : Int) = (33479288410690332215041 : Int) * 840042206246299299825409 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH5) = N3.frac (33479288410690332215041) (9240464268709292298079499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9240464268709292298079499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83164178418383630682715491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9240464268709292298079499 + (33479288410690332215041 : Int) * 9) * (83164178418383630682715491 : Int) = (9541777864405505288014868 : Int) * 9 * 9240464268709292298079499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH5)) = N3.frac (9541777864405505288014868) (83164178418383630682715491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83164178418383630682715491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83164178418383630682715491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9541777864405505288014868 : Int) * 83164178418383630682715491 = (9541777864405505288014868 : Int) * 83164178418383630682715491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH5)) = q11EdgeS002G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 4 1 q11EdgeS002G006082P08LogH5 q11EdgeS002G006082P08LogH4 q11EdgeS002G006082P08LogH5_exact hBridge32
theorem q11EdgeS002G006082P08LogH3_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 3 3 = q11EdgeS002G006082P08LogH3 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH3 = N3.frac (72097583450752064457645444244473807225403588317935) (489029939434678984916006197970663339475512237975733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH4 = N3.frac (9541777864405505288014868) (83164178418383630682715491) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83164178418383630682715491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69861419919239854988000885424380477067930319710819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (9541777864405505288014868 : Int) * (69861419919239854988000885424380477067930319710819 : Int) = (319451933073172781377794117156190022496181229588 : Int) * 840042206246299299825409 * 83164178418383630682715491 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH4) = N3.frac (319451933073172781377794117156190022496181229588) (69861419919239854988000885424380477067930319710819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69861419919239854988000885424380477067930319710819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489029939434678984916006197970663339475512237975733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69861419919239854988000885424380477067930319710819 + (319451933073172781377794117156190022496181229588 : Int) * 7) * (489029939434678984916006197970663339475512237975733 : Int) = (72097583450752064457645444244473807225403588317935 : Int) * 7 * 69861419919239854988000885424380477067930319710819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH4)) = N3.frac (72097583450752064457645444244473807225403588317935) (489029939434678984916006197970663339475512237975733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489029939434678984916006197970663339475512237975733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489029939434678984916006197970663339475512237975733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72097583450752064457645444244473807225403588317935 : Int) * 489029939434678984916006197970663339475512237975733 = (72097583450752064457645444244473807225403588317935 : Int) * 489029939434678984916006197970663339475512237975733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH4)) = q11EdgeS002G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 3 2 q11EdgeS002G006082P08LogH4 q11EdgeS002G006082P08LogH3 q11EdgeS002G006082P08LogH4_exact hBridge32
theorem q11EdgeS002G006082P08LogH2_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 2 4 = q11EdgeS002G006082P08LogH2 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH2 = N3.frac (422874668193509572476421590178519917319915239707769031690095596445964101472) (2054028946216009295335530874033158008383507731538583360197426488732393998985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH3 = N3.frac (72097583450752064457645444244473807225403588317935) (489029939434678984916006197970663339475512237975733) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489029939434678984916006197970663339475512237975733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (410805789243201859067106174806631601676701546307716672039485297746478799797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (72097583450752064457645444244473807225403588317935 : Int) * (410805789243201859067106174806631601676701546307716672039485297746478799797 : Int) = (2413775790061542681863083074377663128642738680010471930122059739897060335 : Int) * 840042206246299299825409 * 489029939434678984916006197970663339475512237975733 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH3) = N3.frac (2413775790061542681863083074377663128642738680010471930122059739897060335) (410805789243201859067106174806631601676701546307716672039485297746478799797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (410805789243201859067106174806631601676701546307716672039485297746478799797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2054028946216009295335530874033158008383507731538583360197426488732393998985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 410805789243201859067106174806631601676701546307716672039485297746478799797 + (2413775790061542681863083074377663128642738680010471930122059739897060335 : Int) * 5) * (2054028946216009295335530874033158008383507731538583360197426488732393998985 : Int) = (422874668193509572476421590178519917319915239707769031690095596445964101472 : Int) * 5 * 410805789243201859067106174806631601676701546307716672039485297746478799797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH3)) = N3.frac (422874668193509572476421590178519917319915239707769031690095596445964101472) (2054028946216009295335530874033158008383507731538583360197426488732393998985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2054028946216009295335530874033158008383507731538583360197426488732393998985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2054028946216009295335530874033158008383507731538583360197426488732393998985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422874668193509572476421590178519917319915239707769031690095596445964101472 : Int) * 2054028946216009295335530874033158008383507731538583360197426488732393998985 = (422874668193509572476421590178519917319915239707769031690095596445964101472 : Int) * 2054028946216009295335530874033158008383507731538583360197426488732393998985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH3)) = q11EdgeS002G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 2 3 q11EdgeS002G006082P08LogH3 q11EdgeS002G006082P08LogH2 q11EdgeS002G006082P08LogH3_exact hBridge32
theorem q11EdgeS002G006082P08LogH1_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 1 5 = q11EdgeS002G006082P08LogH1 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH1 = N3.frac (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307) (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH2 = N3.frac (422874668193509572476421590178519917319915239707769031690095596445964101472) (2054028946216009295335530874033158008383507731538583360197426488732393998985) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2054028946216009295335530874033158008383507731538583360197426488732393998985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (422874668193509572476421590178519917319915239707769031690095596445964101472 : Int) * (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) = (14157542978025484673412669715524776742976089732073076797268976887068450550643175984953935048640352 : Int) * 840042206246299299825409 * 2054028946216009295335530874033158008383507731538583360197426488732393998985 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH2) = N3.frac (14157542978025484673412669715524776742976089732073076797268976887068450550643175984953935048640352) (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 + (14157542978025484673412669715524776742976089732073076797268976887068450550643175984953935048640352 : Int) * 3) * (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) = (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307 : Int) * 3 * 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH2)) = N3.frac (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307) (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307 : Int) * 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 = (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307 : Int) * 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH2)) = q11EdgeS002G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 1 4 q11EdgeS002G006082P08LogH2 q11EdgeS002G006082P08LogH1 q11EdgeS002G006082P08LogH2_exact hBridge32
theorem q11EdgeS002G006082P08LogH0_exact : hsum (q11EdgeS002G006082P08LogY ^ 2) 0 6 = q11EdgeS002G006082P08LogH0 := by
  have hBridge1 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt2 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge6 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge8 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P08LogH0 = N3.frac (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372) (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P08LogH1 = N3.frac (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307) (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865) := rfl
  have hInt19 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33479288410690332215041 : Int) * (589314545535711382088176215078777247086268640480625188795933893343340316252156110014930204989710307 : Int) * (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) = (19729831634604982131025307451889180503878283886680347706608337115961865460912459857177766117789661302394204776844218127587 : Int) * 840042206246299299825409 * 1725471007673057692244290636089757411029877652245656335995994749368815597104538802089928809823209865 := rfl
  have hBridge23 : ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH1) = N3.frac (19729831634604982131025307451889180503878283886680347706608337115961865460912459857177766117789661302394204776844218127587) (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 + (19729831634604982131025307451889180503878283886680347706608337115961865460912459857177766117789661302394204776844218127587 : Int) * 1) * (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) = (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372 : Int) * 1 * 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH1)) = N3.frac (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372) (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372 : Int) * 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 = (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372 : Int) * 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P08LogY ^ 2) * q11EdgeS002G006082P08LogH1)) = q11EdgeS002G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 0 5 q11EdgeS002G006082P08LogH1 q11EdgeS002G006082P08LogH0 q11EdgeS002G006082P08LogH1_exact hBridge32
theorem q11EdgeS002G006082P08LogP0_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P08LogP0 := by
  have hBridge1 : q11EdgeS002G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P08LogP1_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P08LogP1 := by
  have hBridge1 : q11EdgeS002G006082P08LogP1 = N3.frac (33479288410690332215041) (840042206246299299825409) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33479288410690332215041 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 1 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP0 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33479288410690332215041 : Int) * 840042206246299299825409 = (33479288410690332215041 : Int) * 840042206246299299825409 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP0 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 0 q11EdgeS002G006082P08LogP0 q11EdgeS002G006082P08LogP1 q11EdgeS002G006082P08LogP0_exact hBridge19
theorem q11EdgeS002G006082P08LogP2_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P08LogP2 := by
  have hBridge1 : q11EdgeS002G006082P08LogP2 = N3.frac (1120862752486183990752620116516743413466631681) (705670908275150050383847327518994717857882017281) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP1 = N3.frac (33479288410690332215041) (840042206246299299825409) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705670908275150050383847327518994717857882017281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33479288410690332215041 : Int) * (33479288410690332215041 : Int) * (705670908275150050383847327518994717857882017281 : Int) = (1120862752486183990752620116516743413466631681 : Int) * 840042206246299299825409 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP1 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (1120862752486183990752620116516743413466631681) (705670908275150050383847327518994717857882017281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705670908275150050383847327518994717857882017281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705670908275150050383847327518994717857882017281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1120862752486183990752620116516743413466631681 : Int) * 705670908275150050383847327518994717857882017281 = (1120862752486183990752620116516743413466631681 : Int) * 705670908275150050383847327518994717857882017281 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP1 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 1 q11EdgeS002G006082P08LogP1 q11EdgeS002G006082P08LogP2 q11EdgeS002G006082P08LogP1_exact hBridge19
theorem q11EdgeS002G006082P08LogP3_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P08LogP3 := by
  have hBridge1 : q11EdgeS002G006082P08LogP3 = N3.frac (37525687359285166033412481368117586639126658949424384366886035313921) (592793346671286953920788131034100435319915651237686395439372724020892929) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP2 = N3.frac (1120862752486183990752620116516743413466631681) (705670908275150050383847327518994717857882017281) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (705670908275150050383847327518994717857882017281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592793346671286953920788131034100435319915651237686395439372724020892929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1120862752486183990752620116516743413466631681 : Int) * (33479288410690332215041 : Int) * (592793346671286953920788131034100435319915651237686395439372724020892929 : Int) = (37525687359285166033412481368117586639126658949424384366886035313921 : Int) * 705670908275150050383847327518994717857882017281 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP2 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (37525687359285166033412481368117586639126658949424384366886035313921) (592793346671286953920788131034100435319915651237686395439372724020892929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592793346671286953920788131034100435319915651237686395439372724020892929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592793346671286953920788131034100435319915651237686395439372724020892929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37525687359285166033412481368117586639126658949424384366886035313921 : Int) * 592793346671286953920788131034100435319915651237686395439372724020892929 = (37525687359285166033412481368117586639126658949424384366886035313921 : Int) * 592793346671286953920788131034100435319915651237686395439372724020892929 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP2 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 2 q11EdgeS002G006082P08LogP2 q11EdgeS002G006082P08LogP3 q11EdgeS002G006082P08LogP2_exact hBridge19
theorem q11EdgeS002G006082P08LogP4_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P08LogP4 := by
  have hBridge1 : q11EdgeS002G006082P08LogP4 = N3.frac (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761) (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP3 = N3.frac (37525687359285166033412481368117586639126658949424384366886035313921) (592793346671286953920788131034100435319915651237686395439372724020892929) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (592793346671286953920788131034100435319915651237686395439372724020892929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37525687359285166033412481368117586639126658949424384366886035313921 : Int) * (33479288410690332215041 : Int) * (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 : Int) = (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761 : Int) * 592793346671286953920788131034100435319915651237686395439372724020892929 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP3 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761) (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761 : Int) * 497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 = (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761 : Int) * 497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP3 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 3 q11EdgeS002G006082P08LogP3 q11EdgeS002G006082P08LogP4 q11EdgeS002G006082P08LogP3_exact hBridge19
theorem q11EdgeS002G006082P08LogP5_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P08LogP5 := by
  have hBridge1 : q11EdgeS002G006082P08LogP5 = N3.frac (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201) (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP4 = N3.frac (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761) (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1256333309910904555943023542883179155963352761188622100895982731128136256125479631712885761 : Int) * (33479288410690332215041 : Int) * (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 : Int) = (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201 : Int) * 497971430785875235856938134513638502461725152163248581817025901693741875066244964528117982632961 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP4 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201) (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201 : Int) * 418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 = (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201 : Int) * 418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP4 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 4 q11EdgeS002G006082P08LogP4 q11EdgeS002G006082P08LogP5 q11EdgeS002G006082P08LogP4_exact hBridge19
theorem q11EdgeS002G006082P08LogP6_exact : (q11EdgeS002G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P08LogP6 := by
  have hBridge1 : q11EdgeS002G006082P08LogP6 = N3.frac (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241) (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041) := rfl
  have hBridge2 : q11EdgeS002G006082P08LogP5 = N3.frac (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201) (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049) := rfl
  have hBridge3 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hInt4 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge8 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge10 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge9.trans hBridge8
  have hInt11 : (418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42061145222464372389060050580070043843146815000639955842248930256736569134120732782185447964500215346333318931201 : Int) * (33479288410690332215041 : Int) * (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 : Int) = (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241 : Int) * 418317019364992961505650801328923644065000345155401532782852482204142535646245885145483479841371761589947804521428706049 * 840042206246299299825409 := rfl
  have hBridge15 : (q11EdgeS002G006082P08LogP5 * (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241) (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241 : Int) * 351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 = (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241 : Int) * 351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 := rfl
  have hBridge19 : (q11EdgeS002G006082P08LogP5 * (q11EdgeS002G006082P08LogY ^ 2)) = q11EdgeS002G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08LogY ^ 2) 5 q11EdgeS002G006082P08LogP5 q11EdgeS002G006082P08LogP6 q11EdgeS002G006082P08LogP5_exact hBridge19
def q11EdgeS002G006082P08LogPositive : QI := ⟨((79286221925 : Rat) / 274877906944), ((317144891367 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P08LogPositive_exact : logPos q11EdgeS002G006082P08LogArgument q11EdgeS002G006082P08LogK = q11EdgeS002G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P08LogArgument q11EdgeS002G006082P08LogK q11EdgeS002G006082P08LogDown q11EdgeS002G006082P08LogUp q11EdgeS002G006082P08LogY q11EdgeS002G006082P08LogH0 q11EdgeS002G006082P08LogP6 q11EdgeS002G006082P08LogPositive
    q11EdgeS002G006082P08LogDown_exact q11EdgeS002G006082P08LogUp_exact q11EdgeS002G006082P08LogY_exact q11EdgeS002G006082P08LogH0_exact q11EdgeS002G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08LogDown = N3.frac (366782350209) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G006082P08LogUp = N3.frac (733564700419) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P08LogY = N3.frac (-182973463679) (916538164097) := rfl
  have hBridge7 : q11EdgeS002G006082P08LogH0 = N3.frac (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372) (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785) := rfl
  have hBridge8 : q11EdgeS002G006082P08LogP6 = N3.frac (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241) (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (366782350209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366782350208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916538164097 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916538164096 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182973463679 : Int) * 1 < (0 : Int) * 916538164097 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182973463678 rfl
  have hBridge16 : q11EdgeS002G006082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P08LogY) = N3.frac (182973463679) (916538164097) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182973463679) (916538164097))
  have hInt18 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182973463679 : Int) * (1469198303734305593748105334056609607189104479850146658799192187953315751475154451886278023768142815211563347443594684587372 : Int) * (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) = (-268824302465577374623955480816073219690898065828396997036617197557016561000157763773129045020436178116397794854278229521544971744061588 : Int) * 916538164097 * 1449468472099700611617080026604720426685226195963466311092583850837353886014241992029100257650353153909169142666750466459785 := rfl
  have hBridge22 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0) = N3.frac (-268824302465577374623955480816073219690898065828396997036617197557016561000157763773129045020436178116397794854278229521544971744061588) (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-268824302465577374623955480816073219690898065828396997036617197557016561000157763773129045020436178116397794854278229521544971744061588 : Int) * (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) = (-537648604931154749247910961632146439381796131656793994073234395114033122000315527546258090040872356232795589708556459043089943488123176 : Int) * 1 * 1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) = N3.frac (-537648604931154749247910961632146439381796131656793994073234395114033122000315527546258090040872356232795589708556459043089943488123176) (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322075132892127804100325387709517783177253961476662349050387011966645283134515381113224931053896473294039561802804524528926975635596985810563257249474030977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182973463679 : Int) * (1408177211786814497711567167083398501578960271674508941379472425628367076230177665157712719381998293965171498884747007695687085016394241 : Int) * (322075132892127804100325387709517783177253961476662349050387011966645283134515381113224931053896473294039561802804524528926975635596985810563257249474030977 : Int) = (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 916538164097 * 351403951857744595532329804809832001835441581566945547985270031605660547342757794885426533040701728585184690825423838563541652254573706482199041 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) = N3.frac (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639) (322075132892127804100325387709517783177253961476662349050387011966645283134515381113224931053896473294039561802804524528926975635596985810563257249474030977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916538164097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182973463679 : Int) * (-182973463679 : Int) * (840042206246299299825409 : Int) = (33479288410690332215041 : Int) * 916538164097 * 916538164097 := rfl
  have hBridge37 : (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) = N3.frac (33479288410690332215041) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P08LogY ^ 2) = (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogY) := pow_two q11EdgeS002G006082P08LogY
  have hBridge39 : (q11EdgeS002G006082P08LogY ^ 2) = N3.frac (33479288410690332215041) (840042206246299299825409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840042206246299299825409 - (33479288410690332215041 : Int) * 1) * (840042206246299299825409 : Int) = (806562917835608967610368 : Int) * 1 * 840042206246299299825409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2)) = N3.frac (806562917835608967610368) (840042206246299299825409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (322075132892127804100325387709517783177253961476662349050387011966645283134515381113224931053896473294039561802804524528926975635596985810563257249474030977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840042206246299299825409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (309239056104760472360900783030091183756486434739200702887214219155589715386075056492299296851391965078263766767133754939487791054281053328607876728806703104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (806562917835608967610368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 840042206246299299825409 * (309239056104760472360900783030091183756486434739200702887214219155589715386075056492299296851391965078263766767133754939487791054281053328607876728806703104 : Int) = (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 322075132892127804100325387709517783177253961476662349050387011966645283134515381113224931053896473294039561802804524528926975635596985810563257249474030977 * (806562917835608967610368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))) = N3.frac (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639) (309239056104760472360900783030091183756486434739200702887214219155589715386075056492299296851391965078263766767133754939487791054281053328607876728806703104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (309239056104760472360900783030091183756486434739200702887214219155589715386075056492299296851391965078263766767133754939487791054281053328607876728806703104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * (154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 : Int) = (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 1 * 309239056104760472360900783030091183756486434739200702887214219155589715386075056492299296851391965078263766767133754939487791054281053328607876728806703104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2)))) = N3.frac (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639) (154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G006082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G006082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G006082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733564700419 : Int) * 549755813888 - (366782350209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733564700418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366782350209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (733564700418 : Int) = (1 : Int) * 1099511627776 * (366782350209 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) / q11EdgeS002G006082P08LogDown) = N3.frac (1) (733564700418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-537648604931154749247910961632146439381796131656793994073234395114033122000315527546258090040872356232795589708556459043089943488123176 : Int) * 154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 - (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145) * (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) = (-6570415596198394750041725605983422149398717629148016135728138988231001301002517311486056212155951402133896052301553878454749211502235721093765365832193758743 : Int) * 1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 * 154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) = N3.frac (-6570415596198394750041725605983422149398717629148016135728138988231001301002517311486056212155951402133896052301553878454749211502235721093765365832193758743) (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6570415596198394750041725605983422149398717629148016135728138988231001301002517311486056212155951402133896052301553878454749211502235721093765365832193758743 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960) * (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Int) = (446592697748981681791945961161716188682711770810696178501068568436986064042109897181331748145280128885733398374877414582818337630996713683314206212666184789039637475445657 : Int) * 16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogK : Rat) * L2.lo)) = N3.frac (446592697748981681791945961161716188682711770810696178501068568436986064042109897181331748145280128885733398374877414582818337630996713683314206212666184789039637475445657) (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-537648604931154749247910961632146439381796131656793994073234395114033122000315527546258090040872356232795589708556459043089943488123176 : Int) * 154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 + (257659061914470193188138063664503140092540911419819734295657638026894051974681837259451772066558384167276272142194245619710734335196596775158272639 : Int) * 1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145) * (1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360 : Int) = (-597310503826362886182089548770402616350278019064947703415090435103899755941342399709351853424643569832421397924866975326723421032998319154770913004450591323 : Int) * 1328493172334743265314866557952218376188031704961526564853105868838498826836981960169435657945604358627603564714426943213869718981339145 * 154619528052380236180450391515045591878243217369600351443607109577794857693037528246149648425695982539131883383566877469743895527140526664303938364403351552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) = N3.frac (-597310503826362886182089548770402616350278019064947703415090435103899755941342399709351853424643569832421397924866975326723421032998319154770913004450591323) (1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733564700418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-597310503826362886182089548770402616350278019064947703415090435103899755941342399709351853424643569832421397924866975326723421032998319154770913004450591323 : Int) * 733564700418 + (1 : Int) * 1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360) * (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) = (-6570415542067860025421120253777377228787811696623019854872483503585692708321798569536934078755608913656164634803556170035697332500494937799189620505210169833 : Int) * 1475913676863629527177026464461798831565048893073457900143522409606223641615358224167792098608916196964440705024956557665737184577250481795628502569304719360 * 733564700418 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) / q11EdgeS002G006082P08LogDown)) = N3.frac (-6570415542067860025421120253777377228787811696623019854872483503585692708321798569536934078755608913656164634803556170035697332500494937799189620505210169833) (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6570415542067860025421120253777377228787811696623019854872483503585692708321798569536934078755608913656164634803556170035697332500494937799189620505210169833 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960) * (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Int) = (446592702911271751814227646290075491719387531426433718555663659538548242614030052559176615227695845909924027435879744083556550860845127668461573151956550409629076250342503 : Int) * 16235050445499924798947291109079787147215537823808036901578746505668460057768940465845713084698078166608847755274522134323109030349755299751913528262351912960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) / q11EdgeS002G006082P08LogDown)) + ((q11EdgeS002G006082P08LogK : Rat) * L2.hi)) = N3.frac (446592702911271751814227646290075491719387531426433718555663659538548242614030052559176615227695845909924027435879744083556550860845127668461573151956550409629076250342503) (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317144887700 : Int) * 1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 ≤ (446592697748981681791945961161716188682711770810696178501068568436986064042109897181331748145280128885733398374877414582818337630996713683314206212666184789039637475445657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 949803448307916262909248971236456481218313264575703223159273015782440043278361684292233329307515685366484152169657608105882912932690160601474721489382964412185559099768832 rfl
  have hInt115 : (446592697748981681791945961161716188682711770810696178501068568436986064042109897181331748145280128885733398374877414582818337630996713683314206212666184789039637475445657 : Int) * 1099511627776 < ((317144887700 : Int)+1) * 1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598491615235396267507935010571231959792690022149153811674515522737272410351030984035643055875635384904897965604783360819889661525408756382312197938713035587814440900231167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogK : Rat) * L2.lo))) = N3.frac (317144887700) 1099511627776 := root129_rdn_cert (317144887700 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317144891367 : Int)-1) * 1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 < (446592702911271751814227646290075491719387531426433718555663659538548242614030052559176615227695845909924027435879744083556550860845127668461573151956550409629076250342503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898058440604135958587400446298857117412758839467662048148134700605302163321889726890670219469725398267722102553643748220033040083365008698144971897929212393307951048163327 rfl
  have hInt119 : (446592702911271751814227646290075491719387531426433718555663659538548242614030052559176615227695845909924027435879744083556550860845127668461573151956550409629076250342503 : Int) * 1099511627776 ≤ (317144891367 : Int) * 1548295063543312530417183981807688441011003286724857034833788538519712453629392668327876385183151070271382117774440968925772574458098916983786919428096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650236622939176571829783535508831323598244447257194986685653837914410290307502941437206165713425672003660015220797220705739534374733908285641947530166787606692048951836672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) / q11EdgeS002G006082P08LogDown)) + ((q11EdgeS002G006082P08LogK : Rat) * L2.hi))) = N3.frac (317144891367) 1099511627776 := root129_rup_cert (317144891367 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P08LogPositive.lo = N3.frac (79286221925) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G006082P08LogPositive.hi = N3.frac (317144891367) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317144887700 : Int) * 274877906944 = (79286221925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogK : Rat) * L2.lo))) = q11EdgeS002G006082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317144891367 : Int) * 1099511627776 = (317144891367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P08LogY * q11EdgeS002G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P08LogY) * q11EdgeS002G006082P08LogP6) / ((1 : Rat) - (q11EdgeS002G006082P08LogY ^ 2))))) + ((q11EdgeS002G006082P08LogUp - q11EdgeS002G006082P08LogDown) / q11EdgeS002G006082P08LogDown)) + ((q11EdgeS002G006082P08LogK : Rat) * L2.hi))) = q11EdgeS002G006082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P08LogValue : QI := ⟨((79286221925 : Rat) / 274877906944), ((317144891367 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P08LogValue_exact : logI q11EdgeS002G006082P08LogArgument = q11EdgeS002G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P08LogArgument q11EdgeS002G006082P08LogK q11EdgeS002G006082P08LogPositive q11EdgeS002G006082P08LogValue q11EdgeS002G006082P08LogK_exact q11EdgeS002G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08LogArgument = N3.frac (2103364898784576089748745291988187357792961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (2103364898784576089748745291988187357792961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103364898784576089748745291988187357792960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P08LogPositive.lo = N3.frac (79286221925) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G006082P08LogPositive.hi = N3.frac (317144891367) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P08LogValue.lo = N3.frac (79286221925) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G006082P08LogValue.hi = N3.frac (317144891367) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79286221925 : Int) * 274877906944 = (79286221925 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G006082P08LogPositive.lo = q11EdgeS002G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317144891367 : Int) * 1099511627776 = (317144891367 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P08LogPositive.hi = q11EdgeS002G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P08AtanMagnitude : Rat := ((1437773410148500802719 : Rat) / 190190745975000000000)
def q11EdgeS002G006082P08AtanReduced : Rat := ((190190745975000000000 : Rat) / 1437773410148500802719)
def q11EdgeS002G006082P08AtanRatio : Rat := ((-677010426248500802719 : Rat) / 5941284386569003210876)
def q11EdgeS002G006082P08AtanDown : Rat := ((-125289548077 : Rat) / 1099511627776)
def q11EdgeS002G006082P08AtanUp : Rat := ((-31322387019 : Rat) / 274877906944)
def q11EdgeS002G006082P08AtanIndex : Nat := 1
theorem q11EdgeS002G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P08AtanArgument = q11EdgeS002G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P08AtanArgument = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (1437773410148500802719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437773410148500802719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P08AtanMagnitude = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437773410148500802719 : Int) * 190190745975000000000 = (1437773410148500802719 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082P08AtanArgument = q11EdgeS002G006082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P08AtanMagnitude = q11EdgeS002G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P08AtanMagnitude = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (1437773410148500802719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247582664173500802718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (1437773410148500802719 : Int) = (190190745975000000000 : Int) * 1 * (1437773410148500802719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P08AtanMagnitude) = N3.frac (190190745975000000000) (1437773410148500802719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P08AtanReduced = N3.frac (190190745975000000000) (1437773410148500802719) := rfl
  have hInt14 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 1437773410148500802719 = (190190745975000000000 : Int) * 1437773410148500802719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P08AtanMagnitude) = q11EdgeS002G006082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P08AtanIndex_exact : atIdx q11EdgeS002G006082P08AtanReduced = q11EdgeS002G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P08AtanReduced = N3.frac (190190745975000000000) (1437773410148500802719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1437773410148500802719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437773410148500802718 rfl
  have hInt12 : (1 : Int) * 1437773410148500802719 ≤ (190190745975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83752557651499197281 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G006082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1437773410148500802719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437773410148500802718 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (190190745975000000000 : Int) * 8 < (3 : Int) * 1437773410148500802719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2791794262645502408156 rfl
  have hBridge25 : q11EdgeS002G006082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G006082P08AtanIndex]
theorem q11EdgeS002G006082P08AtanRatio_exact : (q11EdgeS002G006082P08AtanReduced - (q11EdgeS002G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P08AtanReduced * ((q11EdgeS002G006082P08AtanIndex : Rat) / 4)) = q11EdgeS002G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P08AtanReduced = N3.frac (190190745975000000000) (1437773410148500802719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G006082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G006082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G006082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5751093640594003210876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 4 - (1 : Int) * 1437773410148500802719) * (5751093640594003210876 : Int) = (-677010426248500802719 : Int) * 1437773410148500802719 * 4 := rfl
  have hBridge16 : (q11EdgeS002G006082P08AtanReduced - ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-677010426248500802719) (5751093640594003210876) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (1 : Int) * (1437773410148500802719 : Int) = (47547686493750000000 : Int) * 1437773410148500802719 * 4 := rfl
  have hBridge22 : (q11EdgeS002G006082P08AtanReduced * ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (47547686493750000000) (1437773410148500802719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1437773410148500802719 + (47547686493750000000 : Int) * 1) * (1437773410148500802719 : Int) = (1485321096642250802719 : Int) * 1 * 1437773410148500802719 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P08AtanReduced * ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1485321096642250802719) (1437773410148500802719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5751093640594003210876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437773410148500802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5941284386569003210876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1485321096642250802719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-677010426248500802719 : Int) * 1437773410148500802719 * (5941284386569003210876 : Int) = (-677010426248500802719 : Int) * 5751093640594003210876 * (1485321096642250802719 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P08AtanReduced - ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P08AtanReduced * ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-677010426248500802719) (5941284386569003210876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P08AtanRatio = N3.frac (-677010426248500802719) (5941284386569003210876) := rfl
  have hInt35 : (5941284386569003210876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5941284386569003210876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-677010426248500802719 : Int) * 5941284386569003210876 = (-677010426248500802719 : Int) * 5941284386569003210876 := rfl
  have hBridge38 : ((q11EdgeS002G006082P08AtanReduced - ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P08AtanReduced * ((q11EdgeS002G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P08AtanDown_exact : rdn q11EdgeS002G006082P08AtanRatio = q11EdgeS002G006082P08AtanDown := by
  have hBridge1 : q11EdgeS002G006082P08AtanRatio = N3.frac (-677010426248500802719) (5941284386569003210876) := rfl
  have hInt2 : 0 < (5941284386569003210876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125289548077 : Int) * 5941284386569003210876 ≤ (-677010426248500802719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4353866189805634562508 rfl
  have hInt4 : (-677010426248500802719 : Int) * 1099511627776 < ((-125289548077 : Int)+1) * 5941284386569003210876 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1587418196763368648367 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P08AtanRatio) = N3.frac (-125289548077) 1099511627776 := root129_rdn_cert (-125289548077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125289548077 : Int) * 1099511627776 = (-125289548077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P08AtanRatio) = q11EdgeS002G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P08AtanUp_exact : rup q11EdgeS002G006082P08AtanRatio = q11EdgeS002G006082P08AtanUp := by
  have hBridge1 : q11EdgeS002G006082P08AtanRatio = N3.frac (-677010426248500802719) (5941284386569003210876) := rfl
  have hInt2 : 0 < (5941284386569003210876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125289548076 : Int)-1) * 5941284386569003210876 < (-677010426248500802719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4353866189805634562507 rfl
  have hInt4 : (-677010426248500802719 : Int) * 1099511627776 ≤ (-125289548076 : Int) * 5941284386569003210876 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1587418196763368648368 rfl
  have hBridge5 : (rup q11EdgeS002G006082P08AtanRatio) = N3.frac (-125289548076) 1099511627776 := root129_rup_cert (-125289548076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P08AtanUp = N3.frac (-31322387019) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125289548076 : Int) * 274877906944 = (-31322387019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P08AtanRatio) = q11EdgeS002G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P08AtanH0 : Rat := ((8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082P08AtanH1 : Rat := ((2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082P08AtanH2 : Rat := ((1213182255649510477418569432894588491217561892775323460899695667293720496413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082P08AtanH3 : Rat := ((143242950970711801392475385438158171991812650532399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082P08AtanH4 : Rat := ((13156906778044870872186575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P08AtanP1 : Rat := ((15697470857338894397929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082P08AtanP2 : Rat := ((246410591317003884319296926723253659399489041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082P08AtanP3 : Rat := ((3868023076138312891645667696524481318620540421494514007239928596089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082P08AtanP4 : Rat := ((60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082P08AtanP5 : Rat := ((953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082P08AtanP6 : Rat := ((14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082P08AtanH6_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 6 0 = q11EdgeS002G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P08AtanH5_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 5 1 = q11EdgeS002G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15697470857338894397929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH6)) = q11EdgeS002G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 5 0 q11EdgeS002G006082P08AtanH6 q11EdgeS002G006082P08AtanH5 q11EdgeS002G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06b1ce8561389f0f : q11EdgeS002G006082P08AtanH4 = N3.frac (13156906778044870872186575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanH4_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 4 2 = q11EdgeS002G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH4 = N3.frac (13156906778044870872186575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06b1ce8561389f0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15697470857338894397929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15697470857338894397929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH5) = N3.frac (-15697470857338894397929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15697470857338894397929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13156906778044870872186575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH5)) = N3.frac (13156906778044870872186575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13156906778044870872186575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13156906778044870872186575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH5)) = q11EdgeS002G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 4 1 q11EdgeS002G006082P08AtanH5 q11EdgeS002G006082P08AtanH4 q11EdgeS002G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5bc31b4707a1b4f2 : q11EdgeS002G006082P08AtanH3 = N3.frac (143242950970711801392475385438158171991812650532399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanH3_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 3 3 = q11EdgeS002G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH3 = N3.frac (143242950970711801392475385438158171991812650532399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bc31b4707a1b4f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH4 = N3.frac (13156906778044870872186575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06b1ce8561389f0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15697470857338894397929 : Int) * (13156906778044870872186575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-206530160721083929955630428679120993446381603175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH4) = N3.frac (-206530160721083929955630428679120993446381603175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-206530160721083929955630428679120993446381603175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143242950970711801392475385438158171991812650532399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH4)) = N3.frac (143242950970711801392475385438158171991812650532399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143242950970711801392475385438158171991812650532399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143242950970711801392475385438158171991812650532399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH4)) = q11EdgeS002G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 3 2 q11EdgeS002G006082P08AtanH4 q11EdgeS002G006082P08AtanH3 q11EdgeS002G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_741d7dd48f66449b : q11EdgeS002G006082P08AtanH2 = N3.frac (1213182255649510477418569432894588491217561892775323460899695667293720496413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanH2_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 2 4 = q11EdgeS002G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH2 = N3.frac (1213182255649510477418569432894588491217561892775323460899695667293720496413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741d7dd48f66449b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH3 = N3.frac (143242950970711801392475385438158171991812650532399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bc31b4707a1b4f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15697470857338894397929 : Int) * (143242950970711801392475385438158171991812650532399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2248552048381972596531147024050808050176889551896095415715486040413001671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH3) = N3.frac (-2248552048381972596531147024050808050176889551896095415715486040413001671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2248552048381972596531147024050808050176889551896095415715486040413001671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213182255649510477418569432894588491217561892775323460899695667293720496413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH3)) = N3.frac (1213182255649510477418569432894588491217561892775323460899695667293720496413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213182255649510477418569432894588491217561892775323460899695667293720496413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213182255649510477418569432894588491217561892775323460899695667293720496413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH3)) = q11EdgeS002G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 2 3 q11EdgeS002G006082P08AtanH3 q11EdgeS002G006082P08AtanH2 q11EdgeS002G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_679968d82f9c1d5b : q11EdgeS002G006082P08AtanH1 = N3.frac (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanH1_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 1 5 = q11EdgeS002G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH1 = N3.frac (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_679968d82f9c1d5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH2 = N3.frac (1213182255649510477418569432894588491217561892775323460899695667293720496413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741d7dd48f66449b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15697470857338894397929 : Int) * (1213182255649510477418569432894588491217561892775323460899695667293720496413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19043893102698854995700637275582163431980572792887787018024738636662176487373475840375290639128677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH2) = N3.frac (-19043893102698854995700637275582163431980572792887787018024738636662176487373475840375290639128677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19043893102698854995700637275582163431980572792887787018024738636662176487373475840375290639128677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH2)) = N3.frac (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH2)) = q11EdgeS002G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 1 4 q11EdgeS002G006082P08AtanH2 q11EdgeS002G006082P08AtanH1 q11EdgeS002G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_baae661b95c1ec86 : q11EdgeS002G006082P08AtanH0 = N3.frac (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanH0_exact : hsum (-q11EdgeS002G006082P08AtanDown ^ 2) 0 6 = q11EdgeS002G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge8 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (-15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P08AtanH0 = N3.frac (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baae661b95c1ec86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P08AtanH1 = N3.frac (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_679968d82f9c1d5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15697470857338894397929 : Int) * (2448021133385952290170549433350250528934143150529046162270808318398001606789266359436145919772616603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-38427740399475716456260907792257088606534912644080316501343746836875220770129337705989010549690835571628369611254634215187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH1) = N3.frac (-38427740399475716456260907792257088606534912644080316501343746836875220770129337705989010549690835571628369611254634215187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-38427740399475716456260907792257088606534912644080316501343746836875220770129337705989010549690835571628369611254634215187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH1)) = N3.frac (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P08AtanDown ^ 2)) * q11EdgeS002G006082P08AtanH1)) = q11EdgeS002G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P08AtanDown ^ 2) 0 5 q11EdgeS002G006082P08AtanH1 q11EdgeS002G006082P08AtanH0 q11EdgeS002G006082P08AtanH1_exact hBridge33
theorem q11EdgeS002G006082P08AtanP0_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43cf55ed81d2b1e0 : q11EdgeS002G006082P08AtanP1 = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP1_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP1 = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43cf55ed81d2b1e0
  have hBridge2 : q11EdgeS002G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP0 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15697470857338894397929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15697470857338894397929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP0 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 0 q11EdgeS002G006082P08AtanP0 q11EdgeS002G006082P08AtanP1 q11EdgeS002G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_012827424d17e16b : q11EdgeS002G006082P08AtanP2 = N3.frac (246410591317003884319296926723253659399489041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP2_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP2 = N3.frac (246410591317003884319296926723253659399489041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_012827424d17e16b
  have hBridge2 : q11EdgeS002G006082P08AtanP1 = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43cf55ed81d2b1e0
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15697470857338894397929 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (246410591317003884319296926723253659399489041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP1 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (246410591317003884319296926723253659399489041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246410591317003884319296926723253659399489041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (246410591317003884319296926723253659399489041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP1 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 1 q11EdgeS002G006082P08AtanP1 q11EdgeS002G006082P08AtanP2 q11EdgeS002G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_77258e2b8e97a281 : q11EdgeS002G006082P08AtanP3 = N3.frac (3868023076138312891645667696524481318620540421494514007239928596089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP3_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP3 = N3.frac (3868023076138312891645667696524481318620540421494514007239928596089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77258e2b8e97a281
  have hBridge2 : q11EdgeS002G006082P08AtanP2 = N3.frac (246410591317003884319296926723253659399489041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_012827424d17e16b
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246410591317003884319296926723253659399489041 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3868023076138312891645667696524481318620540421494514007239928596089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP2 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (3868023076138312891645667696524481318620540421494514007239928596089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3868023076138312891645667696524481318620540421494514007239928596089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3868023076138312891645667696524481318620540421494514007239928596089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP2 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 2 q11EdgeS002G006082P08AtanP2 q11EdgeS002G006082P08AtanP3 q11EdgeS002G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c2bfdf55aff2a7d9 : q11EdgeS002G006082P08AtanP4 = N3.frac (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP4_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP4 = N3.frac (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2bfdf55aff2a7d9
  have hBridge2 : q11EdgeS002G006082P08AtanP3 = N3.frac (3868023076138312891645667696524481318620540421494514007239928596089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77258e2b8e97a281
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3868023076138312891645667696524481318620540421494514007239928596089 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP3 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP3 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 3 q11EdgeS002G006082P08AtanP3 q11EdgeS002G006082P08AtanP4 q11EdgeS002G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42003bde0217f11a : q11EdgeS002G006082P08AtanP5 = N3.frac (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP5_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP5 = N3.frac (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42003bde0217f11a
  have hBridge2 : q11EdgeS002G006082P08AtanP4 = N3.frac (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2bfdf55aff2a7d9
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60718179513195510069318639510243443254101733090283546076982057358728034426893531879099681 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP4 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP4 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 4 q11EdgeS002G006082P08AtanP4 q11EdgeS002G006082P08AtanP5 q11EdgeS002G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d992149d5069c73 : q11EdgeS002G006082P08AtanP6 = N3.frac (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanP6_exact : (q11EdgeS002G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P08AtanP6 = N3.frac (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d992149d5069c73
  have hBridge2 : q11EdgeS002G006082P08AtanP5 = N3.frac (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42003bde0217f11a
  have hBridge3 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125289548077 : Int) * (-125289548077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15697470857338894397929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P08AtanDown ^ 2) = (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanDown) := pow_two q11EdgeS002G006082P08AtanDown
  have hBridge10 : (q11EdgeS002G006082P08AtanDown ^ 2) = N3.frac (15697470857338894397929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (953121853419058017145848728254743000848676544027737197805389622848189679218975794914323357947448471411070960649 : Int) * (15697470857338894397929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P08AtanP5 * (q11EdgeS002G006082P08AtanDown ^ 2)) = N3.frac (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P08AtanP5 * (q11EdgeS002G006082P08AtanDown ^ 2)) = q11EdgeS002G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P08AtanDown ^ 2) 5 q11EdgeS002G006082P08AtanP5 q11EdgeS002G006082P08AtanP6 q11EdgeS002G006082P08AtanP5_exact hBridge19
def q11EdgeS002G006082P08AtanSeries : QI := ⟨((-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333 : Rat) / (45045 * 2 ^ 520)), ((-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082P08AtanShifted : QI := ⟨((1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G006082P08AtanPositive : QI := ⟨((21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G006082P08AtanValue : QI := ⟨((197812923943 : Rat) / 137438953472), ((791251695773 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cd250f42fad4b46a : q11EdgeS002G006082P08AtanSeries.lo = N3.frac (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09c9dca56756a02b : q11EdgeS002G006082P08AtanSeries.hi = N3.frac (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanSeries_exact : atser q11EdgeS002G006082P08AtanRatio = q11EdgeS002G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P08AtanRatio q11EdgeS002G006082P08AtanDown q11EdgeS002G006082P08AtanUp q11EdgeS002G006082P08AtanH0 q11EdgeS002G006082P08AtanP6 q11EdgeS002G006082P08AtanSeries
    q11EdgeS002G006082P08AtanDown_exact q11EdgeS002G006082P08AtanUp_exact q11EdgeS002G006082P08AtanH0_exact q11EdgeS002G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08AtanDown = N3.frac (-125289548077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P08AtanUp = N3.frac (-31322387019) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082P08AtanH0 = N3.frac (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baae661b95c1ec86
  have hBridge7 : q11EdgeS002G006082P08AtanP6 = N3.frac (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d992149d5069c73
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-125289548077 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125289548076 rfl
  have hBridge11 : q11EdgeS002G006082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-125289548077 : Int) * (8909068087171662546701499023198179055945895659509179155456890923576468789518225401685732138565986750353776121274315430332653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1116213114428960441596977719634956793128787766942900924020422392270378919190233695132227173619807222795394430104892925613925872146458281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) = N3.frac (-1116213114428960441596977719634956793128787766942900924020422392270378919190233695132227173619807222795394430104892925613925872146458281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G006082P08AtanDown) = N3.frac (125289548077) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-125289548077) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (125289548077 : Int) * (14961602517538496689206590987164303691590427777106121035629692420516173921094452685562506168223965512014506178887277568467238506095921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) = N3.frac (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat)) = N3.frac (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1116213114428960441596977719634956793128787766942900924020422392270378919190233695132227173619807222795394430104892925613925872146458281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) - (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat))) = N3.frac (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1116213114428960441596977719634956793128787766942900924020422392270378919190233695132227173619807222795394430104892925613925872146458281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1874532417930103716640654508471596917265747481572733591424507378488983673643057034205785380352305576721131393021111125278119738008930551703093917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17542445104926679983592706192370938852015696498409655659575696243665333139297386978216270897561649311525469791403815502066070097149900452430452563188382601142523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) + (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat))) = N3.frac (-17542445104926679983592706192370938852015696498409655659575696243665333139297386978216270897561649311525469791403815502066070097149900452430452563188382601142523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31322387019 : Int) * 1099511627776 - (-125289548077 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G006082P08AtanUp - q11EdgeS002G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17542445104926679983592706192370938852015696498409655659575696243665333139297386978216270897561649311525469791403815502066070097149900452430452563188382601142523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) + (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P08AtanUp - q11EdgeS002G006082P08AtanDown)) = N3.frac (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G006082P08AtanSeries.lo = N3.frac (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd250f42fad4b46a
  have hBridge53 : q11EdgeS002G006082P08AtanSeries.hi = N3.frac (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c9dca56756a02b
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) - (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat))) = q11EdgeS002G006082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G006082P08AtanDown * q11EdgeS002G006082P08AtanH0) + (((-q11EdgeS002G006082P08AtanDown) * q11EdgeS002G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P08AtanUp - q11EdgeS002G006082P08AtanDown)) = q11EdgeS002G006082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dfa7677016420748 : q11EdgeS002G006082P08AtanShifted.lo = N3.frac (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_789a89fe1bd07d57 : q11EdgeS002G006082P08AtanShifted.hi = N3.frac (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanShifted_exact : atanS q11EdgeS002G006082P08AtanReduced = q11EdgeS002G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P08AtanReduced q11EdgeS002G006082P08AtanRatio q11EdgeS002G006082P08AtanIndex q11EdgeS002G006082P08AtanSeries q11EdgeS002G006082P08AtanShifted
    q11EdgeS002G006082P08AtanIndex_exact q11EdgeS002G006082P08AtanRatio_exact q11EdgeS002G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G006082P08AtanSeries.lo = N3.frac (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd250f42fad4b46a
  have hBridge9 : q11EdgeS002G006082P08AtanSeries.hi = N3.frac (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c9dca56756a02b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17542445104939670493248961811127258587759404665046307289622995287453904975430315635074617282808695404211311269050492942619706397248077822214854451911685041987333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G006082P08AtanSeries.lo) = N3.frac (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17542445104786060820143722322308354804799663322167210056239352618174882414051062108241134555203330123112974795562921097953706335821574998365979022376760760164603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G006082P08AtanSeries.hi) = N3.frac (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G006082P08AtanShifted.lo = N3.frac (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfa7677016420748
  have hBridge21 : q11EdgeS002G006082P08AtanShifted.hi = N3.frac (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789a89fe1bd07d57
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G006082P08AtanSeries.lo) = q11EdgeS002G006082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G006082P08AtanSeries.hi) = q11EdgeS002G006082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G006082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5ae9feb311d2844e : q11EdgeS002G006082P08AtanPositive.lo = N3.frac (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88a4afdd05c9b393 : q11EdgeS002G006082P08AtanPositive.hi = N3.frac (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P08AtanPositive_exact : atanP q11EdgeS002G006082P08AtanMagnitude = q11EdgeS002G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P08AtanMagnitude q11EdgeS002G006082P08AtanReduced q11EdgeS002G006082P08AtanShifted q11EdgeS002G006082P08AtanPositive
    q11EdgeS002G006082P08AtanReduced_exact q11EdgeS002G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08AtanMagnitude = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (1437773410148500802719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247582664173500802718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P08AtanShifted.lo = N3.frac (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfa7677016420748
  have hBridge24 : q11EdgeS002G006082P08AtanShifted.hi = N3.frac (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789a89fe1bd07d57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1939229512072398654926785263937734548310258898885049853913864560850015575960821419410335523297569445746671111337561887685252133026846714899486010615175672866403020745135660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P08AtanShifted.hi) = N3.frac (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1939229512057749294898092608429742080661647728652876068622617728729694516395713393539774350783463391634599390022066676551776602996297467243697818869000715777620958490766565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P08AtanShifted.lo) = N3.frac (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P08AtanPositive.lo = N3.frac (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ae9feb311d2844e
  have hBridge46 : q11EdgeS002G006082P08AtanPositive.hi = N3.frac (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a4afdd05c9b393
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P08AtanShifted.hi) = q11EdgeS002G006082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P08AtanShifted.lo) = q11EdgeS002G006082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P08AtanValue_exact : atanI q11EdgeS002G006082P08AtanArgument = q11EdgeS002G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P08AtanArgument q11EdgeS002G006082P08AtanMagnitude q11EdgeS002G006082P08AtanPositive q11EdgeS002G006082P08AtanValue
    q11EdgeS002G006082P08AtanMagnitude_exact q11EdgeS002G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08AtanArgument = N3.frac (1437773410148500802719) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (1437773410148500802719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437773410148500802719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P08AtanPositive.lo = N3.frac (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ae9feb311d2844e
  have hBridge10 : q11EdgeS002G006082P08AtanPositive.hi = N3.frac (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a4afdd05c9b393
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1582503391544 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1741744919900891561675555995620294812953872707701164173257989694554915021507591595776836176314745945560654451878303696242001289621930891108349848101248630472957197164899991552 rfl
  have hInt13 : (21222143466388098275046183363927663908619173915046876703973917765822601578223880233198270424402317905740005714660291206724977082432885380507617761363439271277081898987010351627 : Int) * 1099511627776 < ((1582503391544 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13003243073367279491798856993739625568205991388699821170969496273034119664397264936694853954567289330325514616774290643619017842489009861900368504425095561527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P08AtanPositive.lo) = N3.frac (1582503391544) 1099511627776 := root129_rdn_cert (1582503391544 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1582503391546 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3103898698718680981089265714012144230953664256908712135812047312340274421145458861411912371101502387152766492253462352329335943188783531003962677745175283613317128443444330495 rfl
  have hInt17 : (21222143466402747635148600959401997231535157150225850091170963918424927564510125688906776770345948242514435886630196594237883457806697599862711048770168932130907553004011167221 : Int) * 1099511627776 ≤ (1582503391546 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11641089294549490072385147275347776150206199839492273208415438655248760264759397671059777759780532888733402576399131987531683188922157222004755674781168908386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G006082P08AtanPositive.hi) = N3.frac (1582503391546) 1099511627776 := root129_rup_cert (1582503391546 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P08AtanValue.lo = N3.frac (197812923943) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G006082P08AtanValue.hi = N3.frac (791251695773) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582503391544 : Int) * 137438953472 = (197812923943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P08AtanPositive.lo) = q11EdgeS002G006082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582503391546 : Int) * 549755813888 = (791251695773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P08AtanPositive.hi) = q11EdgeS002G006082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P08 : EV := ⟨⟨((-837805326083 : Rat) / 1099511627776), ((-418902661991 : Rat) / 549755813888)⟩, ⟨((79286221925 : Rat) / 549755813888), ((317144891367 : Rat) / 2199023255552)⟩, ⟨((197812923943 : Rat) / 137438953472), ((791251695773 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082P08AtU_exact : edge q11EdgeS002G006082P08U q11EdgeS002G006082Y = q11EdgeS002G006082P08 := by
  refine q11Edge082_exact q11EdgeS002G006082P08U q11EdgeS002G006082Y q11EdgeS002G006082P08LogArgument q11EdgeS002G006082P08AtanArgument q11EdgeS002G006082P08LogValue q11EdgeS002G006082P08AtanValue q11EdgeS002G006082P08
    q11EdgeS002G006082P08LogArgument_exact q11EdgeS002G006082P08AtanArgument_exact q11EdgeS002G006082P08LogValue_exact q11EdgeS002G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P08U = N3.frac (1437773410148500802719) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (1437773410148500802719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437773410148500802719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P08LogValue.lo = N3.frac (79286221925) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G006082P08LogValue.hi = N3.frac (317144891367) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79286221925 : Int) * (549755813888 : Int) = (79286221925 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) = N3.frac (79286221925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317144891367 : Int) * (2199023255552 : Int) = (317144891367 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) = N3.frac (317144891367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P08AtanValue.lo = N3.frac (197812923943) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G006082P08AtanValue.hi = N3.frac (791251695773) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79286221925 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470469591963 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470469591963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1437773410148500802719 : Int) * (-470469591963 : Int) * (690228432330996787786169712640000 : Int) = (-676428669607816215891385890947397 : Int) * 1255518204436151405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (-676428669607816215891385890947397) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (197812923943 : Int) * (539240962758591240457945088 : Int) = (117569336150672213685703125 : Int) * 251103640887230281 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.lo) = N3.frac (117569336150672213685703125) (539240962758591240457945088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539240962758591240457945088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-676428669607816215891385890947397 : Int) * 539240962758591240457945088 + (117569336150672213685703125 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (-525939919334955782373685890947397 : Int) * 690228432330996787786169712640000 * 539240962758591240457945088 := rfl
  have hBridge57 : ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.lo)) = N3.frac (-525939919334955782373685890947397) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317144891367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881878364185 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881878364185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (32481337992046907660525633536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1437773410148500802719 : Int) * (-1881878364185 : Int) * (32481337992046907660525633536000 : Int) = (-31831937331281761982952836708459 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (-31831937331281761982952836708459) (32481337992046907660525633536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (791251695773 : Int) * (2156963851034364961831780352 : Int) = (470277344603283200823984375 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.hi) = N3.frac (470277344603283200823984375) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (32481337992046907660525633536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-31831937331281761982952836708459 : Int) * 2156963851034364961831780352 + (470277344603283200823984375 : Int) * 32481337992046907660525633536000) * (552182745864797430228935770112000 : Int) = (-420751934413349454299258224043803 : Int) * 32481337992046907660525633536000 * 2156963851034364961831780352 := rfl
  have hBridge77 : ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.hi)) = N3.frac (-420751934413349454299258224043803) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-837805326083 : Int) * 690228432330996787786169712640000 ≤ (-525939919334955782373685890947397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473295924942484711436308529020928 rfl
  have hInt80 : (-525939919334955782373685890947397 : Int) * 1099511627776 < ((-837805326083 : Int)+1) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216932507388512076349861183619071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.lo))) = N3.frac (-837805326083) 1099511627776 := root129_rdn_cert (-837805326083 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552182745864797430228935770112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-837805323982 : Int)-1) * 552182745864797430228935770112000 < (-420751934413349454299258224043803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356514426720639392225030540623871 rfl
  have hInt84 : (-420751934413349454299258224043803 : Int) * 1099511627776 ≤ (-837805323982 : Int) * 552182745864797430228935770112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195668319144158038003905229488128 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.hi))) = N3.frac (-837805323982) 1099511627776 := root129_rup_cert (-837805323982 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P08.g.lo = N3.frac (-837805326083) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-837805326083 : Int) * 1099511627776 = (-837805326083 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.lo))) = q11EdgeS002G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P08.g.hi = N3.frac (-418902661991) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-837805323982 : Int) * 549755813888 = (-418902661991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P08AtanValue.hi))) = q11EdgeS002G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P08.l.lo = N3.frac (79286221925) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79286221925 : Int) * 549755813888 = (79286221925 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.lo) = q11EdgeS002G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P08.l.hi = N3.frac (317144891367) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317144891367 : Int) * 2199023255552 = (317144891367 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P08LogValue.hi) = q11EdgeS002G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P08.a.lo = N3.frac (197812923943) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197812923943 : Int) * 137438953472 = (197812923943 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G006082P08AtanValue.lo = q11EdgeS002G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P08.a.hi = N3.frac (791251695773) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791251695773 : Int) * 549755813888 = (791251695773 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082P08AtanValue.hi = q11EdgeS002G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P08_exact : edge (q11EdgeS002G006082X - pinnedEdge 8) q11EdgeS002G006082Y = q11EdgeS002G006082P08 := by
  rw [q11EdgeS002G006082P08U_exact]
  exact q11EdgeS002G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
