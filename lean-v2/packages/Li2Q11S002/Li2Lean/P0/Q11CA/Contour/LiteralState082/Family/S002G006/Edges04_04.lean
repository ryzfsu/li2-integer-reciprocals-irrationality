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
def q11EdgeS002G006082P04U : Rat := ((2065532512366576505219 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082P04LogArgument : Rat := ((4302597079497908502165367694434575534237961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082P04AtanArgument : Rat := ((2065532512366576505219 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082P04U_exact : q11EdgeS002G006082X - pinnedEdge 4 = q11EdgeS002G006082P04U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (24 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (2065532512366576505219 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 4) = N3.frac (2065532512366576505219) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P04U = N3.frac (2065532512366576505219) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2065532512366576505219 : Int) * 1255518204436151405000 = (2065532512366576505219 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 4) = q11EdgeS002G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P04LogArgument_exact : q11EdgeS002G006082P04U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P04LogArgument := by
  have hBridge1 : q11EdgeS002G006082P04U = N3.frac (2065532512366576505219) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2065532512366576505219 : Int) * (2065532512366576505219 : Int) * (1576325961670577673545581288083474025000000 : Int) = (4266424559643381523464742694434575534237961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082P04U * q11EdgeS002G006082P04U) = N3.frac (4266424559643381523464742694434575534237961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04U ^ 2) = (q11EdgeS002G006082P04U * q11EdgeS002G006082P04U) := pow_two q11EdgeS002G006082P04U
  have hBridge8 : (q11EdgeS002G006082P04U ^ 2) = N3.frac (4266424559643381523464742694434575534237961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4266424559643381523464742694434575534237961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P04U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P04LogArgument = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 = (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P04U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P04AtanArgument_exact : q11EdgeS002G006082P04U / q11EdgeS002G006082Y = q11EdgeS002G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P04U = N3.frac (2065532512366576505219) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2065532512366576505219 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (2065532512366576505219 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P04U / q11EdgeS002G006082Y) = N3.frac (2065532512366576505219) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P04AtanArgument = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2065532512366576505219 : Int) * 190190745975000000000 = (2065532512366576505219 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P04U / q11EdgeS002G006082Y) = q11EdgeS002G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P04LogK : Int := 2
def q11EdgeS002G006082P04LogDown : Rat := ((46892620419 : Rat) / 68719476736)
def q11EdgeS002G006082P04LogUp : Rat := ((750281926705 : Rat) / 1099511627776)
def q11EdgeS002G006082P04LogY : Rat := ((-21826856317 : Rat) / 115612097155)
theorem q11EdgeS002G006082P04LogK_exact : logRed q11EdgeS002G006082P04LogArgument = q11EdgeS002G006082P04LogK := by
  have hBridge1 : q11EdgeS002G006082P04LogArgument = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (190738576268174162877293422525201046347641 : Int) * 4302597079497908502165367694434575534237961 + (-520622803375828690289147914529102307803969 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P04LogArgument.num = (4302597079497908502165367694434575534237961 : Int) ∧ q11EdgeS002G006082P04LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (190738576268174162877293422525201046347641) (-520622803375828690289147914529102307803969) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4302597079497908502165367694434575534237961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4302597079497908502165367694434575534237961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4302597079497908502165367694434575534237961 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4302597079497908502165367694434575534237961 : Int) * 1 * (3152651923341155347091162576166948050000000 : Int) = (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (4302597079497908502165367694434575534237961) (3152651923341155347091162576166948050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3152651923341155347091162576166948050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152651923341155347091162576166948049999999 rfl
  have hInt41 : (4 : Int) * 3152651923341155347091162576166948050000000 < (4302597079497908502165367694434575534237961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297183545129104118131452778635934402713882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4302597079497908502165367694434575534237961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G006082P04LogDown_exact : rdn (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK) = q11EdgeS002G006082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogArgument = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4302597079497908502165367694434575534237961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK) = N3.frac (4302597079497908502165367694434575534237961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750281926704 : Int) * 6305303846682310694182325152333896100000000 ≤ (4302597079497908502165367694434575534237961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62368177494815285648453350653864441204736 rfl
  have hInt18 : (4302597079497908502165367694434575534237961 : Int) * 1099511627776 < ((750281926704 : Int)+1) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6242935669187495408533871801680031658795263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK)) = N3.frac (750281926704) 1099511627776 := root129_rdn_cert (750281926704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P04LogDown = N3.frac (46892620419) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750281926704 : Int) * 68719476736 = (46892620419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK)) = q11EdgeS002G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P04LogUp_exact : rup (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK) = q11EdgeS002G006082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogArgument = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4302597079497908502165367694434575534237961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (4302597079497908502165367694434575534237961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK) = N3.frac (4302597079497908502165367694434575534237961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750281926705 : Int)-1) * 6305303846682310694182325152333896100000000 < (4302597079497908502165367694434575534237961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62368177494815285648453350653864441204735 rfl
  have hInt18 : (4302597079497908502165367694434575534237961 : Int) * 1099511627776 ≤ (750281926705 : Int) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6242935669187495408533871801680031658795264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK)) = N3.frac (750281926705) 1099511627776 := root129_rup_cert (750281926705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P04LogUp = N3.frac (750281926705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750281926705 : Int) * 1099511627776 = (750281926705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P04LogArgument / pow2z q11EdgeS002G006082P04LogK)) = q11EdgeS002G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P04LogY_exact : logCoordinate q11EdgeS002G006082P04LogDown = q11EdgeS002G006082P04LogY := by
  have hBridge1 : q11EdgeS002G006082P04LogDown = N3.frac (46892620419) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46892620419 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21826856317 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P04LogDown - (1 : Rat)) = N3.frac (-21826856317) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46892620419 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115612097155 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P04LogDown + (1 : Rat)) = N3.frac (115612097155) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21826856317 : Int) * 68719476736 * (115612097155 : Int) = (-21826856317 : Int) * 68719476736 * (115612097155 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P04LogDown - (1 : Rat)) / (q11EdgeS002G006082P04LogDown + (1 : Rat))) = N3.frac (-21826856317) (115612097155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P04LogDown = ((q11EdgeS002G006082P04LogDown - (1 : Rat)) / (q11EdgeS002G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P04LogDown = N3.frac (-21826856317) (115612097155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt23 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21826856317 : Int) * 115612097155 = (-21826856317 : Int) * 115612097155 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P04LogDown = q11EdgeS002G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P04LogH0 : Rat := ((42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316 : Rat) / 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875)
def q11EdgeS002G006082P04LogH1 : Rat := ((1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369 : Rat) / 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875)
def q11EdgeS002G006082P04LogH2 : Rat := ((48518888994914087095323709021562405459250512848464012120657779979296 : Rat) / 236404026699458384526157007678568870267296201532897621529680125296875)
def q11EdgeS002G006082P04LogH3 : Rat := ((18191380214116413814374644761310899984825105823 : Rat) / 123807328152309862970678641008131520841955533125)
def q11EdgeS002G006082P04LogH4 : Rat := ((151315432004495415274676 : Rat) / 1323249543849138750308475)
def q11EdgeS002G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P04LogP1 : Rat := ((476411656682962804489 : Rat) / 13366157008577159094025)
def q11EdgeS002G006082P04LogP2 : Rat := ((226968066623405217812455639883480038551121 : Rat) / 178654153177936310202999481974215758790700625)
def q11EdgeS002G006082P04LogP3 : Rat := ((108130232634185555487639712987698973659809964576299434354782169 : Rat) / 2387919461610690752789464724025948184518143449827248702320001265625)
def q11EdgeS002G006082P04LogP4 : Rat := ((51514503266766509631037680186087118028060374078706905506642270960928248348930356641 : Rat) / 31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625)
def q11EdgeS002G006082P04LogP5 : Rat := ((24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449 : Rat) / 426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625)
def q11EdgeS002G006082P04LogP6 : Rat := ((11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561 : Rat) / 5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625)
theorem q11EdgeS002G006082P04LogH6_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 6 0 = q11EdgeS002G006082P04LogH6 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P04LogH5_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 5 1 = q11EdgeS002G006082P04LogH5 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13366157008577159094025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH6)) = q11EdgeS002G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 5 0 q11EdgeS002G006082P04LogH6 q11EdgeS002G006082P04LogH5 q11EdgeS002G006082P04LogH6_exact hBridge32
theorem q11EdgeS002G006082P04LogH4_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 4 2 = q11EdgeS002G006082P04LogH4 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH4 = N3.frac (151315432004495415274676) (1323249543849138750308475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147027727094348750034275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (1 : Int) * (147027727094348750034275 : Int) = (476411656682962804489 : Int) * 13366157008577159094025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH5) = N3.frac (476411656682962804489) (147027727094348750034275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147027727094348750034275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1323249543849138750308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147027727094348750034275 + (476411656682962804489 : Int) * 9) * (1323249543849138750308475 : Int) = (151315432004495415274676 : Int) * 9 * 147027727094348750034275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH5)) = N3.frac (151315432004495415274676) (1323249543849138750308475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1323249543849138750308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1323249543849138750308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151315432004495415274676 : Int) * 1323249543849138750308475 = (151315432004495415274676 : Int) * 1323249543849138750308475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH5)) = q11EdgeS002G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 4 1 q11EdgeS002G006082P04LogH5 q11EdgeS002G006082P04LogH4 q11EdgeS002G006082P04LogH5_exact hBridge32
theorem q11EdgeS002G006082P04LogH3_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 3 3 = q11EdgeS002G006082P04LogH3 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH3 = N3.frac (18191380214116413814374644761310899984825105823) (123807328152309862970678641008131520841955533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH4 = N3.frac (151315432004495415274676) (1323249543849138750308475) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1323249543849138750308475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17686761164615694710096948715447360120279361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (151315432004495415274676 : Int) * (17686761164615694710096948715447360120279361875 : Int) = (72088435642959872039670863694791409220820564 : Int) * 13366157008577159094025 * 1323249543849138750308475 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH4) = N3.frac (72088435642959872039670863694791409220820564) (17686761164615694710096948715447360120279361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17686761164615694710096948715447360120279361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123807328152309862970678641008131520841955533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17686761164615694710096948715447360120279361875 + (72088435642959872039670863694791409220820564 : Int) * 7) * (123807328152309862970678641008131520841955533125 : Int) = (18191380214116413814374644761310899984825105823 : Int) * 7 * 17686761164615694710096948715447360120279361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH4)) = N3.frac (18191380214116413814374644761310899984825105823) (123807328152309862970678641008131520841955533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123807328152309862970678641008131520841955533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123807328152309862970678641008131520841955533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18191380214116413814374644761310899984825105823 : Int) * 123807328152309862970678641008131520841955533125 = (18191380214116413814374644761310899984825105823 : Int) * 123807328152309862970678641008131520841955533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH4)) = q11EdgeS002G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 3 2 q11EdgeS002G006082P04LogH4 q11EdgeS002G006082P04LogH3 q11EdgeS002G006082P04LogH4_exact hBridge32
theorem q11EdgeS002G006082P04LogH2_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 2 4 = q11EdgeS002G006082P04LogH2 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH2 = N3.frac (48518888994914087095323709021562405459250512848464012120657779979296) (236404026699458384526157007678568870267296201532897621529680125296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH3 = N3.frac (18191380214116413814374644761310899984825105823) (123807328152309862970678641008131520841955533125) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123807328152309862970678641008131520841955533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (18191380214116413814374644761310899984825105823 : Int) * (236404026699458384526157007678568870267296201532897621529680125296875 : Int) = (1238083655022410190092307485848631405791272541884487814721754919921 : Int) * 13366157008577159094025 * 123807328152309862970678641008131520841955533125 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH3) = N3.frac (1238083655022410190092307485848631405791272541884487814721754919921) (236404026699458384526157007678568870267296201532897621529680125296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236404026699458384526157007678568870267296201532897621529680125296875 + (1238083655022410190092307485848631405791272541884487814721754919921 : Int) * 5) * (236404026699458384526157007678568870267296201532897621529680125296875 : Int) = (48518888994914087095323709021562405459250512848464012120657779979296 : Int) * 5 * 236404026699458384526157007678568870267296201532897621529680125296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH3)) = N3.frac (48518888994914087095323709021562405459250512848464012120657779979296) (236404026699458384526157007678568870267296201532897621529680125296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48518888994914087095323709021562405459250512848464012120657779979296 : Int) * 236404026699458384526157007678568870267296201532897621529680125296875 = (48518888994914087095323709021562405459250512848464012120657779979296 : Int) * 236404026699458384526157007678568870267296201532897621529680125296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH3)) = q11EdgeS002G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 2 3 q11EdgeS002G006082P04LogH3 q11EdgeS002G006082P04LogH2 q11EdgeS002G006082P04LogH3_exact hBridge32
theorem q11EdgeS002G006082P04LogH1_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 1 5 = q11EdgeS002G006082P04LogH1 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH1 = N3.frac (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369) (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH2 = N3.frac (48518888994914087095323709021562405459250512848464012120657779979296) (236404026699458384526157007678568870267296201532897621529680125296875) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (236404026699458384526157007678568870267296201532897621529680125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (48518888994914087095323709021562405459250512848464012120657779979296 : Int) * (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) = (23114964286483792309468401451260169482844627949964671333805154363133378740252712515859744 : Int) * 13366157008577159094025 * 236404026699458384526157007678568870267296201532897621529680125296875 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH2) = N3.frac (23114964286483792309468401451260169482844627949964671333805154363133378740252712515859744) (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 + (23114964286483792309468401451260169482844627949964671333805154363133378740252712515859744 : Int) * 3) * (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) = (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369 : Int) * 3 * 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH2)) = N3.frac (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369) (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369 : Int) * 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 = (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369 : Int) * 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH2)) = q11EdgeS002G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 1 4 q11EdgeS002G006082P04LogH2 q11EdgeS002G006082P04LogH1 q11EdgeS002G006082P04LogH2_exact hBridge32
theorem q11EdgeS002G006082P04LogH0_exact : hsum (q11EdgeS002G006082P04LogY ^ 2) 0 6 = q11EdgeS002G006082P04LogH0 := by
  have hBridge1 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt2 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge6 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge8 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P04LogH0 = N3.frac (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316) (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P04LogH1 = N3.frac (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369) (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875) := rfl
  have hInt19 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (476411656682962804489 : Int) * (1076386077061426302313592921338766827549688539584218111939977385766563837911716998903750369 : Int) * (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) = (512802874203309372309960014315360212014236104407715615167418290690394999267607747076123360670500954592208606441 : Int) * 13366157008577159094025 * 3159813338324827530012373559662519974200531734902760321818516694210291377514392859163671875 := rfl
  have hBridge23 : ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH1) = N3.frac (512802874203309372309960014315360212014236104407715615167418290690394999267607747076123360670500954592208606441) (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 + (512802874203309372309960014315360212014236104407715615167418290690394999267607747076123360670500954592208606441 : Int) * 1) * (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) = (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316 : Int) * 1 * 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH1)) = N3.frac (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316) (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316 : Int) * 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 = (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316 : Int) * 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P04LogY ^ 2) * q11EdgeS002G006082P04LogH1)) = q11EdgeS002G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 0 5 q11EdgeS002G006082P04LogH1 q11EdgeS002G006082P04LogH0 q11EdgeS002G006082P04LogH1_exact hBridge32
theorem q11EdgeS002G006082P04LogP0_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P04LogP0 := by
  have hBridge1 : q11EdgeS002G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P04LogP1_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P04LogP1 := by
  have hBridge1 : q11EdgeS002G006082P04LogP1 = N3.frac (476411656682962804489) (13366157008577159094025) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (476411656682962804489 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 1 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP0 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476411656682962804489 : Int) * 13366157008577159094025 = (476411656682962804489 : Int) * 13366157008577159094025 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP0 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 0 q11EdgeS002G006082P04LogP0 q11EdgeS002G006082P04LogP1 q11EdgeS002G006082P04LogP0_exact hBridge19
theorem q11EdgeS002G006082P04LogP2_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P04LogP2 := by
  have hBridge1 : q11EdgeS002G006082P04LogP2 = N3.frac (226968066623405217812455639883480038551121) (178654153177936310202999481974215758790700625) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP1 = N3.frac (476411656682962804489) (13366157008577159094025) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178654153177936310202999481974215758790700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (476411656682962804489 : Int) * (476411656682962804489 : Int) * (178654153177936310202999481974215758790700625 : Int) = (226968066623405217812455639883480038551121 : Int) * 13366157008577159094025 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP1 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (226968066623405217812455639883480038551121) (178654153177936310202999481974215758790700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178654153177936310202999481974215758790700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178654153177936310202999481974215758790700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226968066623405217812455639883480038551121 : Int) * 178654153177936310202999481974215758790700625 = (226968066623405217812455639883480038551121 : Int) * 178654153177936310202999481974215758790700625 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP1 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 1 q11EdgeS002G006082P04LogP1 q11EdgeS002G006082P04LogP2 q11EdgeS002G006082P04LogP1_exact hBridge19
theorem q11EdgeS002G006082P04LogP3_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P04LogP3 := by
  have hBridge1 : q11EdgeS002G006082P04LogP3 = N3.frac (108130232634185555487639712987698973659809964576299434354782169) (2387919461610690752789464724025948184518143449827248702320001265625) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP2 = N3.frac (226968066623405217812455639883480038551121) (178654153177936310202999481974215758790700625) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (178654153177936310202999481974215758790700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2387919461610690752789464724025948184518143449827248702320001265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226968066623405217812455639883480038551121 : Int) * (476411656682962804489 : Int) * (2387919461610690752789464724025948184518143449827248702320001265625 : Int) = (108130232634185555487639712987698973659809964576299434354782169 : Int) * 178654153177936310202999481974215758790700625 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP2 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (108130232634185555487639712987698973659809964576299434354782169) (2387919461610690752789464724025948184518143449827248702320001265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2387919461610690752789464724025948184518143449827248702320001265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387919461610690752789464724025948184518143449827248702320001265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108130232634185555487639712987698973659809964576299434354782169 : Int) * 2387919461610690752789464724025948184518143449827248702320001265625 = (108130232634185555487639712987698973659809964576299434354782169 : Int) * 2387919461610690752789464724025948184518143449827248702320001265625 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP2 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 2 q11EdgeS002G006082P04LogP2 q11EdgeS002G006082P04LogP3 q11EdgeS002G006082P04LogP2_exact hBridge19
theorem q11EdgeS002G006082P04LogP4_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P04LogP4 := by
  have hBridge1 : q11EdgeS002G006082P04LogP4 = N3.frac (51514503266766509631037680186087118028060374078706905506642270960928248348930356641) (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP3 = N3.frac (108130232634185555487639712987698973659809964576299434354782169) (2387919461610690752789464724025948184518143449827248702320001265625) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (2387919461610690752789464724025948184518143449827248702320001265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108130232634185555487639712987698973659809964576299434354782169 : Int) * (476411656682962804489 : Int) * (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 : Int) = (51514503266766509631037680186087118028060374078706905506642270960928248348930356641 : Int) * 2387919461610690752789464724025948184518143449827248702320001265625 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP3 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (51514503266766509631037680186087118028060374078706905506642270960928248348930356641) (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51514503266766509631037680186087118028060374078706905506642270960928248348930356641 : Int) * 31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 = (51514503266766509631037680186087118028060374078706905506642270960928248348930356641 : Int) * 31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP3 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 3 q11EdgeS002G006082P04LogP3 q11EdgeS002G006082P04LogP4 q11EdgeS002G006082P04LogP3_exact hBridge19
theorem q11EdgeS002G006082P04LogP5_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P04LogP5 := by
  have hBridge1 : q11EdgeS002G006082P04LogP5 = N3.frac (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449) (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP4 = N3.frac (51514503266766509631037680186087118028060374078706905506642270960928248348930356641) (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51514503266766509631037680186087118028060374078706905506642270960928248348930356641 : Int) * (476411656682962804489 : Int) * (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 : Int) = (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449 : Int) * 31917306447725530606185591511742626002025573079825861836550673678891832096104978375390625 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP4 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449) (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449 : Int) * 426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 = (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449 : Int) * 426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP4 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 4 q11EdgeS002G006082P04LogP4 q11EdgeS002G006082P04LogP5 q11EdgeS002G006082P04LogP4_exact hBridge19
theorem q11EdgeS002G006082P04LogP6_exact : (q11EdgeS002G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P04LogP6 := by
  have hBridge1 : q11EdgeS002G006082P04LogP6 = N3.frac (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561) (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625) := rfl
  have hBridge2 : q11EdgeS002G006082P04LogP5 = N3.frac (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449) (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625) := rfl
  have hBridge3 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hInt4 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge8 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge10 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge9.trans hBridge8
  have hInt11 : (426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24542109844520132241591217744207474759138422810535895668859071111563660886244578471097167710884325761449 : Int) * (476411656682962804489 : Int) * (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 : Int) = (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561 : Int) * 426611729271171550245473590399832499887223239988434074179885260962589612696825509794476223131682669480478515625 * 13366157008577159094025 := rfl
  have hBridge15 : (q11EdgeS002G006082P04LogP5 * (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561) (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561 : Int) * 5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 = (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561 : Int) * 5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 := rfl
  have hBridge19 : (q11EdgeS002G006082P04LogP5 * (q11EdgeS002G006082P04LogY ^ 2)) = q11EdgeS002G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04LogY ^ 2) 5 q11EdgeS002G006082P04LogP5 q11EdgeS002G006082P04LogP6 q11EdgeS002G006082P04LogP5_exact hBridge19
def q11EdgeS002G006082P04LogPositive : QI := ⟨((69002739319 : Rat) / 68719476736), ((138005478859 : Rat) / 137438953472)⟩
theorem q11EdgeS002G006082P04LogPositive_exact : logPos q11EdgeS002G006082P04LogArgument q11EdgeS002G006082P04LogK = q11EdgeS002G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P04LogArgument q11EdgeS002G006082P04LogK q11EdgeS002G006082P04LogDown q11EdgeS002G006082P04LogUp q11EdgeS002G006082P04LogY q11EdgeS002G006082P04LogH0 q11EdgeS002G006082P04LogP6 q11EdgeS002G006082P04LogPositive
    q11EdgeS002G006082P04LogDown_exact q11EdgeS002G006082P04LogUp_exact q11EdgeS002G006082P04LogY_exact q11EdgeS002G006082P04LogH0_exact q11EdgeS002G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04LogDown = N3.frac (46892620419) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G006082P04LogUp = N3.frac (750281926705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P04LogY = N3.frac (-21826856317) (115612097155) := rfl
  have hBridge7 : q11EdgeS002G006082P04LogH0 = N3.frac (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316) (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875) := rfl
  have hBridge8 : q11EdgeS002G006082P04LogP6 = N3.frac (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561) (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46892620419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46892620418 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115612097155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115612097154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21826856317 : Int) * 1 < (0 : Int) * 115612097155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21826856316 rfl
  have hBridge16 : q11EdgeS002G006082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P04LogY) = N3.frac (21826856317) (115612097155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21826856317) (115612097155))
  have hInt18 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21826856317 : Int) * (42747364072049292846611845463898777700849336863262688958976059125986766656253333216729269450707085233159581653316 : Int) * (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) = (-933040573531107950704452671210726831508362084579166187734632749985809756649448033673873184988961063438046632678757638597172 : Int) * 115612097155 * 42234561197845983474301885449583417488835100758854973343808640835296371656985725469653146090036584278567373046875 := rfl
  have hBridge22 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0) = N3.frac (-933040573531107950704452671210726831508362084579166187734632749985809756649448033673873184988961063438046632678757638597172) (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-933040573531107950704452671210726831508362084579166187734632749985809756649448033673873184988961063438046632678757638597172 : Int) * (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) = (-1866081147062215901408905342421453663016724169158332375469265499971619513298896067347746369977922126876093265357515277194344 : Int) * 1 * 4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) = N3.frac (-1866081147062215901408905342421453663016724169158332375469265499971619513298896067347746369977922126876093265357515277194344) (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (659238601359632758948158892175597729214515820690072300543773163612834174437218457593403807928727547968102457008053789528776746587459461669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21826856317 : Int) * (11692147209523086894046029384712755616075934340573437327084222501889304101499207687366702321844284349105714501855079440344561 : Int) * (659238601359632758948158892175597729214515820690072300543773163612834174437218457593403807928727547968102457008053789528776746587459461669921875 : Int) = (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 115612097155 * 5702159355139091187850348896091674994185999381978534619410114995183128199671298987374586457727400680400731348605677747501601806640625 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) = N3.frac (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837) (659238601359632758948158892175597729214515820690072300543773163612834174437218457593403807928727547968102457008053789528776746587459461669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115612097155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21826856317 : Int) * (-21826856317 : Int) * (13366157008577159094025 : Int) = (476411656682962804489 : Int) * 115612097155 * 115612097155 := rfl
  have hBridge37 : (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) = N3.frac (476411656682962804489) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P04LogY ^ 2) = (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogY) := pow_two q11EdgeS002G006082P04LogY
  have hBridge39 : (q11EdgeS002G006082P04LogY ^ 2) = N3.frac (476411656682962804489) (13366157008577159094025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13366157008577159094025 - (476411656682962804489 : Int) * 1) * (13366157008577159094025 : Int) = (12889745351894196289536 : Int) * 1 * 13366157008577159094025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2)) = N3.frac (12889745351894196289536) (13366157008577159094025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (659238601359632758948158892175597729214515820690072300543773163612834174437218457593403807928727547968102457008053789528776746587459461669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13366157008577159094025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (635741274938765367426549111459966635643200195826834751204105332402852569456185932981643323762462634710017678695072459846746373305139200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12889745351894196289536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 13366157008577159094025 * (635741274938765367426549111459966635643200195826834751204105332402852569456185932981643323762462634710017678695072459846746373305139200000000000 : Int) = (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 659238601359632758948158892175597729214515820690072300543773163612834174437218457593403807928727547968102457008053789528776746587459461669921875 * (12889745351894196289536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))) = N3.frac (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837) (635741274938765367426549111459966635643200195826834751204105332402852569456185932981643323762462634710017678695072459846746373305139200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (635741274938765367426549111459966635643200195826834751204105332402852569456185932981643323762462634710017678695072459846746373305139200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * (317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 : Int) = (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 1 * 635741274938765367426549111459966635643200195826834751204105332402852569456185932981643323762462634710017678695072459846746373305139200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2)))) = N3.frac (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837) (317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G006082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((750281926705 : Int) * 68719476736 - (46892620419 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750281926704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46892620419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (750281926704 : Int) = (1 : Int) * 1099511627776 * (46892620419 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) / q11EdgeS002G006082P04LogDown) = N3.frac (1) (750281926704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1866081147062215901408905342421453663016724169158332375469265499971619513298896067347746369977922126876093265357515277194344 : Int) * 317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 - (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625) * (2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000 : Int) = (-801777028071091512071848823870879214933350952039908705140359050168337965247787815626925261947776289155003745650980429906834066308553969907168937 : Int) * 4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 * 317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) = N3.frac (-801777028071091512071848823870879214933350952039908705140359050168337965247787815626925261947776289155003745650980429906834066308553969907168937) (2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-801777028071091512071848823870879214933350952039908705140359050168337965247787815626925261947776289155003745650980429906834066308553969907168937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000) * (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Int) = (102861033644476758752331665820200640127244403029750891832855059584157894791225037579570007237858706843285652763407555219014950854812846575053440809652763 : Int) * 2097946207297925712507612067817889897622560646228554678973547596929413479205413578839422968416126694543058339693739117494263031906959360000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogK : Rat) * L2.lo)) = N3.frac (102861033644476758752331665820200640127244403029750891832855059584157894791225037579570007237858706843285652763407555219014950854812846575053440809652763) (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1866081147062215901408905342421453663016724169158332375469265499971619513298896067347746369977922126876093265357515277194344 : Int) * 317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 + (255202817179472911730648486164485233149224234213222559925071857106396101662541990481494867669005484935622297875614048901021505919441837 : Int) * 4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625) * (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) = (-4008885123512071626514031945131595987810729372350744067629106295786947257216796368406854937960220179620656722503830489743643104075350458852683443 : Int) * 4882826192504163018157514026396918916996129796706955404779339801978784473226422027445697529912717959118076716908440869140625 * 317870637469382683713274555729983317821600097913417375602052666201426284728092966490821661881231317355008839347536229923373186652569600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) = N3.frac (-4008885123512071626514031945131595987810729372350744067629106295786947257216796368406854937960220179620656722503830489743643104075350458852683443) (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750281926704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4008885123512071626514031945131595987810729372350744067629106295786947257216796368406854937960220179620656722503830489743643104075350458852683443 : Int) * 750281926704 + (1 : Int) * 10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000) * (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) = (-4008885123498090573974793558127036536530705340708302656938821294480775452852816371474628224486237989416067985591241153409282568235811258852683443 : Int) * 10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 * 750281926704 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) / q11EdgeS002G006082P04LogDown)) = N3.frac (-4008885123498090573974793558127036536530705340708302656938821294480775452852816371474628224486237989416067985591241153409282568235811258852683443) (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4008885123498090573974793558127036536530705340708302656938821294480775452852816371474628224486237989416067985591241153409282568235811258852683443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000) * (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Int) = (102861033809099483228947193391493011174716332132967881752183180314853206511692402644309189074232706766599568508991757006811028459343080772886486437768677 : Int) * 10489731036489628562538060339089449488112803231142773394867737984647067396027067894197114842080633472715291698468695587471315159534796800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) / q11EdgeS002G006082P04LogDown)) + ((q11EdgeS002G006082P04LogK : Rat) * L2.hi)) = N3.frac (102861033809099483228947193391493011174716332132967881752183180314853206511692402644309189074232706766599568508991757006811028459343080772886486437768677) (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104043829104 : Int) * 102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 ≤ (102861033644476758752331665820200640127244403029750891832855059584157894791225037579570007237858706843285652763407555219014950854812846575053440809652763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79680726959384316073150961182153805488399385438424331199289103807458035990135366184284140180559203778429724816869935488340440942627258810976819465945088 rfl
  have hInt115 : (102861033644476758752331665820200640127244403029750891832855059584157894791225037579570007237858706843285652763407555219014950854812846575053440809652763 : Int) * 1099511627776 < ((1104043829104 : Int)+1) * 102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22758052693834712857884784316766599668952208615704315234966149948860981549191468719984559449134482478555545675988419858059121162204741189023180534054911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogK : Rat) * L2.lo))) = N3.frac (1104043829104) 1099511627776 := root129_rdn_cert (1104043829104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104043830872 : Int)-1) * 102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 < (102861033809099483228947193391493011174716332132967881752183180314853206511692402644309189074232706766599568508991757006811028459343080772886486437768677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74956837924856562161671443006232830393113196132551030728108434454557701816631532139521435718798261345259155705470656905370796370396869264385773615972351 rfl
  have hInt119 : (102861033809099483228947193391493011174716332132967881752183180314853206511692402644309189074232706766599568508991757006811028459343080772886486437768677 : Int) * 1099511627776 ≤ (1104043830872 : Int) * 102438779653219028931035745498920405157351594054128646434255253756319017539326834904268699629693686256985270492858355346399562104832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27481941728362466769364302492687574764238397921577615706146819301761315722695302764747263910895424911726114787387698441028765734435130735614226384027648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) / q11EdgeS002G006082P04LogDown)) + ((q11EdgeS002G006082P04LogK : Rat) * L2.hi))) = N3.frac (1104043830872) 1099511627776 := root129_rup_cert (1104043830872 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P04LogPositive.lo = N3.frac (69002739319) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G006082P04LogPositive.hi = N3.frac (138005478859) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104043829104 : Int) * 68719476736 = (69002739319 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogK : Rat) * L2.lo))) = q11EdgeS002G006082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104043830872 : Int) * 137438953472 = (138005478859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P04LogY * q11EdgeS002G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P04LogY) * q11EdgeS002G006082P04LogP6) / ((1 : Rat) - (q11EdgeS002G006082P04LogY ^ 2))))) + ((q11EdgeS002G006082P04LogUp - q11EdgeS002G006082P04LogDown) / q11EdgeS002G006082P04LogDown)) + ((q11EdgeS002G006082P04LogK : Rat) * L2.hi))) = q11EdgeS002G006082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P04LogValue : QI := ⟨((69002739319 : Rat) / 68719476736), ((138005478859 : Rat) / 137438953472)⟩
theorem q11EdgeS002G006082P04LogValue_exact : logI q11EdgeS002G006082P04LogArgument = q11EdgeS002G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P04LogArgument q11EdgeS002G006082P04LogK q11EdgeS002G006082P04LogPositive q11EdgeS002G006082P04LogValue q11EdgeS002G006082P04LogK_exact q11EdgeS002G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04LogArgument = N3.frac (4302597079497908502165367694434575534237961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (4302597079497908502165367694434575534237961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4302597079497908502165367694434575534237960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P04LogPositive.lo = N3.frac (69002739319) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G006082P04LogPositive.hi = N3.frac (138005478859) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G006082P04LogValue.lo = N3.frac (69002739319) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G006082P04LogValue.hi = N3.frac (138005478859) (137438953472) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69002739319 : Int) * 68719476736 = (69002739319 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G006082P04LogPositive.lo = q11EdgeS002G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138005478859 : Int) * 137438953472 = (138005478859 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G006082P04LogPositive.hi = q11EdgeS002G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P04AtanMagnitude : Rat := ((2065532512366576505219 : Rat) / 190190745975000000000)
def q11EdgeS002G006082P04AtanReduced : Rat := ((190190745975000000000 : Rat) / 2065532512366576505219)
def q11EdgeS002G006082P04AtanRatio : Rat := ((190190745975000000000 : Rat) / 2065532512366576505219)
def q11EdgeS002G006082P04AtanDown : Rat := ((25310293525 : Rat) / 274877906944)
def q11EdgeS002G006082P04AtanUp : Rat := ((101241174101 : Rat) / 1099511627776)
def q11EdgeS002G006082P04AtanIndex : Nat := 0
theorem q11EdgeS002G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P04AtanArgument = q11EdgeS002G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P04AtanArgument = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (2065532512366576505219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065532512366576505219 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P04AtanMagnitude = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065532512366576505219 : Int) * 190190745975000000000 = (2065532512366576505219 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082P04AtanArgument = q11EdgeS002G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P04AtanMagnitude = q11EdgeS002G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P04AtanMagnitude = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (2065532512366576505219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875341766391576505218 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (2065532512366576505219 : Int) = (190190745975000000000 : Int) * 1 * (2065532512366576505219 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P04AtanMagnitude) = N3.frac (190190745975000000000) (2065532512366576505219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P04AtanReduced = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hInt14 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 2065532512366576505219 = (190190745975000000000 : Int) * 2065532512366576505219 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P04AtanMagnitude) = q11EdgeS002G006082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P04AtanIndex_exact : atIdx q11EdgeS002G006082P04AtanReduced = q11EdgeS002G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P04AtanReduced = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2065532512366576505219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2065532512366576505218 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 2065532512366576505219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544006544566576505218 rfl
  have hBridge13 : q11EdgeS002G006082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P04AtanIndex]
theorem q11EdgeS002G006082P04AtanRatio_exact : (q11EdgeS002G006082P04AtanReduced - (q11EdgeS002G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P04AtanReduced * ((q11EdgeS002G006082P04AtanIndex : Rat) / 4)) = q11EdgeS002G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P04AtanReduced = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 2065532512366576505219) * (2065532512366576505219 : Int) = (190190745975000000000 : Int) * 2065532512366576505219 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P04AtanReduced - ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (2065532512366576505219) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2065532512366576505219 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P04AtanReduced * ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P04AtanReduced * ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (2065532512366576505219 : Int) = (190190745975000000000 : Int) * 2065532512366576505219 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P04AtanReduced - ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P04AtanReduced * ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (2065532512366576505219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P04AtanRatio = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hInt35 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2065532512366576505219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 2065532512366576505219 = (190190745975000000000 : Int) * 2065532512366576505219 := rfl
  have hBridge38 : ((q11EdgeS002G006082P04AtanReduced - ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P04AtanReduced * ((q11EdgeS002G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P04AtanDown_exact : rdn q11EdgeS002G006082P04AtanRatio = q11EdgeS002G006082P04AtanDown := by
  have hBridge1 : q11EdgeS002G006082P04AtanRatio = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hInt2 : 0 < (2065532512366576505219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101241174100 : Int) * 2065532512366576505219 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1188995215753662372100 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((101241174100 : Int)+1) * 2065532512366576505219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876537296612914133118 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P04AtanRatio) = N3.frac (101241174100) 1099511627776 := root129_rdn_cert (101241174100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101241174100 : Int) * 274877906944 = (25310293525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P04AtanRatio) = q11EdgeS002G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P04AtanUp_exact : rup q11EdgeS002G006082P04AtanRatio = q11EdgeS002G006082P04AtanUp := by
  have hBridge1 : q11EdgeS002G006082P04AtanRatio = N3.frac (190190745975000000000) (2065532512366576505219) := rfl
  have hInt2 : 0 < (2065532512366576505219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101241174101 : Int)-1) * 2065532512366576505219 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188995215753662372099 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (101241174101 : Int) * 2065532512366576505219 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 876537296612914133119 rfl
  have hBridge5 : (rup q11EdgeS002G006082P04AtanRatio) = N3.frac (101241174101) 1099511627776 := root129_rup_cert (101241174101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P04AtanUp = N3.frac (101241174101) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101241174101 : Int) * 1099511627776 = (101241174101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P04AtanRatio) = q11EdgeS002G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P04AtanH0 : Rat := ((154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963 : Rat) / (63 * 2 ^ 380))
def q11EdgeS002G006082P04AtanH1 : Rat := ((680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461 : Rat) / (63 * 2 ^ 304))
def q11EdgeS002G006082P04AtanH2 : Rat := ((27012128086534877827699943753104173151818613964970072150841668810244103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS002G006082P04AtanH3 : Rat := ((51044444940910014584786092343438664812970136589 : Rat) / (63 * 2 ^ 152))
def q11EdgeS002G006082P04AtanH4 : Rat := ((75033727487287513207261 : Rat) / (9 * 2 ^ 76))
def q11EdgeS002G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P04AtanP1 : Rat := ((640610958321656925625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G006082P04AtanP2 : Rat := ((410382399921791666647395175302526781640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G006082P04AtanP3 : Rat := ((262895462492240425736857219390675604409726286845499131103515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G006082P04AtanP4 : Rat := ((168413714165569352923632514983935493646934631839999246638860871578584399566650390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G006082P04AtanP5 : Rat := ((107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G006082P04AtanP6 : Rat := ((69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G006082P04AtanH6_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 6 0 = q11EdgeS002G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P04AtanH5_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 5 1 = q11EdgeS002G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-640610958321656925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH6)) = q11EdgeS002G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 5 0 q11EdgeS002G006082P04AtanH6 q11EdgeS002G006082P04AtanH5 q11EdgeS002G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8b1ed518ae1e673 : q11EdgeS002G006082P04AtanH4 = N3.frac (75033727487287513207261) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanH4_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 4 2 = q11EdgeS002G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH4 = N3.frac (75033727487287513207261) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8b1ed518ae1e673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-640610958321656925625 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-58237359847423356875 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH5) = N3.frac (-58237359847423356875) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-58237359847423356875 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75033727487287513207261 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH5)) = N3.frac (75033727487287513207261) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75033727487287513207261 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75033727487287513207261 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH5)) = q11EdgeS002G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 4 1 q11EdgeS002G006082P04AtanH5 q11EdgeS002G006082P04AtanH4 q11EdgeS002G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_767942837b6b0bc3 : q11EdgeS002G006082P04AtanH3 = N3.frac (51044444940910014584786092343438664812970136589) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanH3_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 3 3 = q11EdgeS002G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH3 = N3.frac (51044444940910014584786092343438664812970136589) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_767942837b6b0bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH4 = N3.frac (75033727487287513207261) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8b1ed518ae1e673
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-640610958321656925625 : Int) * (75033727487287513207261 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-48067428072077304758886079534737156686963125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH4) = N3.frac (-48067428072077304758886079534737156686963125) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-48067428072077304758886079534737156686963125 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51044444940910014584786092343438664812970136589 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH4)) = N3.frac (51044444940910014584786092343438664812970136589) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51044444940910014584786092343438664812970136589 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51044444940910014584786092343438664812970136589 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH4)) = q11EdgeS002G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 3 2 q11EdgeS002G006082P04AtanH4 q11EdgeS002G006082P04AtanH3 q11EdgeS002G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bc5c9a6f517176e : q11EdgeS002G006082P04AtanH2 = N3.frac (27012128086534877827699943753104173151818613964970072150841668810244103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanH2_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 2 4 = q11EdgeS002G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH2 = N3.frac (27012128086534877827699943753104173151818613964970072150841668810244103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3bc5c9a6f517176e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH3 = N3.frac (51044444940910014584786092343438664812970136589) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_767942837b6b0bc3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-640610958321656925625 : Int) * (51044444940910014584786092343438664812970136589 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-32699630790593417064881490922322913441525522590164982022154064193125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH3) = N3.frac (-32699630790593417064881490922322913441525522590164982022154064193125) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-32699630790593417064881490922322913441525522590164982022154064193125 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27012128086534877827699943753104173151818613964970072150841668810244103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH3)) = N3.frac (27012128086534877827699943753104173151818613964970072150841668810244103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27012128086534877827699943753104173151818613964970072150841668810244103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27012128086534877827699943753104173151818613964970072150841668810244103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH3)) = q11EdgeS002G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 2 3 q11EdgeS002G006082P04AtanH3 q11EdgeS002G006082P04AtanH2 q11EdgeS002G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c3126b88426c58c : q11EdgeS002G006082P04AtanH1 = N3.frac (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461) (((63 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanH1_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 1 5 = q11EdgeS002G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH1 = N3.frac (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c3126b88426c58c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH2 = N3.frac (27012128086534877827699943753104173151818613964970072150841668810244103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3bc5c9a6f517176e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-640610958321656925625 : Int) * (27012128086534877827699943753104173151818613964970072150841668810244103 : Int) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (-3460853051964490612103868533123024441838662824140659621500153363204671496465648735353167875 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH2) = N3.frac (-3460853051964490612103868533123024441838662824140659621500153363204671496465648735353167875) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 304 : Nat) : Int) + (-3460853051964490612103868533123024441838662824140659621500153363204671496465648735353167875 : Int) * 3) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461 : Int) * 3 * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH2)) = N3.frac (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461 : Int) * ((63 * 2 ^ 304 : Nat) : Int) = (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461 : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH2)) = q11EdgeS002G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 1 4 q11EdgeS002G006082P04AtanH2 q11EdgeS002G006082P04AtanH1 q11EdgeS002G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ebffe9f130f1c55 : q11EdgeS002G006082P04AtanH0 = N3.frac (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963) (((63 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanH0_exact : hsum (-q11EdgeS002G006082P04AtanDown ^ 2) 0 6 = q11EdgeS002G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge8 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (-640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P04AtanH0 = N3.frac (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ebffe9f130f1c55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P04AtanH1 = N3.frac (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c3126b88426c58c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-640610958321656925625 : Int) * (680983234996422834374093882772428037671454717447613920592243037619867445224015484542268350461 : Int) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (-436245322772040532272579889402104430676469049911687076720335280388147098621586864010236629657161699611025311463125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH1) = N3.frac (-436245322772040532272579889402104430676469049911687076720335280388147098621586864010236629657161699611025311463125) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 380 : Nat) : Int) + (-436245322772040532272579889402104430676469049911687076720335280388147098621586864010236629657161699611025311463125 : Int) * 1) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963 : Int) * 1 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH1)) = N3.frac (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963 : Int) * ((63 * 2 ^ 380 : Nat) : Int) = (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963 : Int) * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P04AtanDown ^ 2)) * q11EdgeS002G006082P04AtanH1)) = q11EdgeS002G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P04AtanDown ^ 2) 0 5 q11EdgeS002G006082P04AtanH1 q11EdgeS002G006082P04AtanH0 q11EdgeS002G006082P04AtanH1_exact hBridge33
theorem q11EdgeS002G006082P04AtanP0_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40710ee2ef672d34 : q11EdgeS002G006082P04AtanP1 = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP1_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP1 = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40710ee2ef672d34
  have hBridge2 : q11EdgeS002G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP0 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640610958321656925625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (640610958321656925625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP0 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 0 q11EdgeS002G006082P04AtanP0 q11EdgeS002G006082P04AtanP1 q11EdgeS002G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04218fea99e6786a : q11EdgeS002G006082P04AtanP2 = N3.frac (410382399921791666647395175302526781640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP2_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP2 = N3.frac (410382399921791666647395175302526781640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_04218fea99e6786a
  have hBridge2 : q11EdgeS002G006082P04AtanP1 = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40710ee2ef672d34
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (640610958321656925625 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (410382399921791666647395175302526781640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP1 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (410382399921791666647395175302526781640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410382399921791666647395175302526781640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (410382399921791666647395175302526781640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP1 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 1 q11EdgeS002G006082P04AtanP1 q11EdgeS002G006082P04AtanP2 q11EdgeS002G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da18a01b0d0f0684 : q11EdgeS002G006082P04AtanP3 = N3.frac (262895462492240425736857219390675604409726286845499131103515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP3_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP3 = N3.frac (262895462492240425736857219390675604409726286845499131103515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da18a01b0d0f0684
  have hBridge2 : q11EdgeS002G006082P04AtanP2 = N3.frac (410382399921791666647395175302526781640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_04218fea99e6786a
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410382399921791666647395175302526781640625 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (262895462492240425736857219390675604409726286845499131103515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP2 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (262895462492240425736857219390675604409726286845499131103515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262895462492240425736857219390675604409726286845499131103515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (262895462492240425736857219390675604409726286845499131103515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP2 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 2 q11EdgeS002G006082P04AtanP2 q11EdgeS002G006082P04AtanP3 q11EdgeS002G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58d0c77d0a34b8ce : q11EdgeS002G006082P04AtanP4 = N3.frac (168413714165569352923632514983935493646934631839999246638860871578584399566650390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP4_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP4 = N3.frac (168413714165569352923632514983935493646934631839999246638860871578584399566650390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_58d0c77d0a34b8ce
  have hBridge2 : q11EdgeS002G006082P04AtanP3 = N3.frac (262895462492240425736857219390675604409726286845499131103515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da18a01b0d0f0684
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262895462492240425736857219390675604409726286845499131103515625 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (168413714165569352923632514983935493646934631839999246638860871578584399566650390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP3 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (168413714165569352923632514983935493646934631839999246638860871578584399566650390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168413714165569352923632514983935493646934631839999246638860871578584399566650390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (168413714165569352923632514983935493646934631839999246638860871578584399566650390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP3 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 3 q11EdgeS002G006082P04AtanP3 q11EdgeS002G006082P04AtanP4 q11EdgeS002G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2209d6fbdf77af6 : q11EdgeS002G006082P04AtanP5 = N3.frac (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP5_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP5 = N3.frac (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2209d6fbdf77af6
  have hBridge2 : q11EdgeS002G006082P04AtanP4 = N3.frac (168413714165569352923632514983935493646934631839999246638860871578584399566650390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_58d0c77d0a34b8ce
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168413714165569352923632514983935493646934631839999246638860871578584399566650390625 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP4 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP4 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 4 q11EdgeS002G006082P04AtanP4 q11EdgeS002G006082P04AtanP5 q11EdgeS002G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_732ce936820961f1 : q11EdgeS002G006082P04AtanP6 = N3.frac (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanP6_exact : (q11EdgeS002G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P04AtanP6 = N3.frac (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_732ce936820961f1
  have hBridge2 : q11EdgeS002G006082P04AtanP5 = N3.frac (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2209d6fbdf77af6
  have hBridge3 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25310293525 : Int) * (25310293525 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (640610958321656925625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P04AtanDown ^ 2) = (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanDown) := pow_two q11EdgeS002G006082P04AtanDown
  have hBridge10 : (q11EdgeS002G006082P04AtanDown ^ 2) = N3.frac (640610958321656925625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107887670826114991323432876552944511372385145416188932991594337546844027094322090143550815677642822265625 : Int) * (640610958321656925625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P04AtanP5 * (q11EdgeS002G006082P04AtanDown ^ 2)) = N3.frac (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P04AtanP5 * (q11EdgeS002G006082P04AtanDown ^ 2)) = q11EdgeS002G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P04AtanDown ^ 2) 5 q11EdgeS002G006082P04AtanP5 q11EdgeS002G006082P04AtanP6 q11EdgeS002G006082P04AtanP5_exact hBridge19
def q11EdgeS002G006082P04AtanSeries : QI := ⟨((3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Rat) / (819 * 2 ^ 494)), ((3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS002G006082P04AtanShifted : QI := ⟨((3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Rat) / (819 * 2 ^ 494)), ((3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS002G006082P04AtanPositive : QI := ⟨((5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Rat) / (78105926513671875 * 2 ^ 494)), ((5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS002G006082P04AtanValue : QI := ⟨((1626152326897 : Rat) / 1099511627776), ((1626152326899 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b7511b5fd3d09967 : q11EdgeS002G006082P04AtanSeries.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbda6e38aa10930b : q11EdgeS002G006082P04AtanSeries.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanSeries_exact : atser q11EdgeS002G006082P04AtanRatio = q11EdgeS002G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P04AtanRatio q11EdgeS002G006082P04AtanDown q11EdgeS002G006082P04AtanUp q11EdgeS002G006082P04AtanH0 q11EdgeS002G006082P04AtanP6 q11EdgeS002G006082P04AtanSeries
    q11EdgeS002G006082P04AtanDown_exact q11EdgeS002G006082P04AtanUp_exact q11EdgeS002G006082P04AtanH0_exact q11EdgeS002G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04AtanDown = N3.frac (25310293525) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G006082P04AtanUp = N3.frac (101241174101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P04AtanH0 = N3.frac (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ebffe9f130f1c55
  have hBridge7 : q11EdgeS002G006082P04AtanP6 = N3.frac (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_732ce936820961f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25310293525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25310293525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (25310293525 : Int) * (154709154075531221366076140504913374926825004327546009178326069998829382376648679918433436748952193636065072400369963 : Int) * (((63 * 2 ^ 418 : Nat) : Int) : Int) = (3915734100656145233077138593678499224096316255839584735245776899830068074347440194539323342290501757121444008453740082123389575 : Int) * 274877906944 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) = N3.frac (3915734100656145233077138593678499224096316255839584735245776899830068074347440194539323342290501757121444008453740082123389575) (((63 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25310293525 : Int) * (69114024199008992520636174969096490244175821819293356470732947813484490655947984703976290962034857845237402975559234619140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) = N3.frac (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat)) = N3.frac (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((3915734100656145233077138593678499224096316255839584735245776899830068074347440194539323342290501757121444008453740082123389575 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) - ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat))) = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((3915734100656145233077138593678499224096316255839584735245776899830068074347440194539323342290501757121444008453740082123389575 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1749296239170870614811831208201089972127388971954414360356708981047799411537163279989850158889906883344607692620112629234790802001953125 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3846238546335915331610939805389249027262653852399591821491692276972210899349672282392113541161949879695376343611729273275012046918668852029798715840475 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) + ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat))) = N3.frac (3846238546335915331610939805389249027262653852399591821491692276972210899349672282392113541161949879695376343611729273275012046918668852029798715840475) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101241174101 : Int) * 274877906944 - (25310293525 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G006082P04AtanUp - q11EdgeS002G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((3846238546335915331610939805389249027262653852399591821491692276972210899349672282392113541161949879695376343611729273275012046918668852029798715840475 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 494 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * ((819 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) + ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P04AtanUp - q11EdgeS002G006082P04AtanDown)) = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P04AtanSeries.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7511b5fd3d09967
  have hBridge52 : q11EdgeS002G006082P04AtanSeries.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbda6e38aa10930b
  have hInt53 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) - ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat))) = q11EdgeS002G006082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanH0) + ((q11EdgeS002G006082P04AtanDown * q11EdgeS002G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P04AtanUp - q11EdgeS002G006082P04AtanDown)) = q11EdgeS002G006082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a492721056cfb15 : q11EdgeS002G006082P04AtanShifted.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f24aebaec4571b5 : q11EdgeS002G006082P04AtanShifted.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanShifted_exact : atanS q11EdgeS002G006082P04AtanReduced = q11EdgeS002G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P04AtanReduced q11EdgeS002G006082P04AtanRatio q11EdgeS002G006082P04AtanIndex q11EdgeS002G006082P04AtanSeries q11EdgeS002G006082P04AtanShifted
    q11EdgeS002G006082P04AtanIndex_exact q11EdgeS002G006082P04AtanRatio_exact q11EdgeS002G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04AtanSeries.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7511b5fd3d09967
  have hBridge5 : q11EdgeS002G006082P04AtanSeries.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbda6e38aa10930b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P04AtanSeries.lo) = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P04AtanSeries.hi) = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P04AtanShifted.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a492721056cfb15
  have hBridge17 : q11EdgeS002G006082P04AtanShifted.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f24aebaec4571b5
  have hInt18 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P04AtanSeries.lo) = q11EdgeS002G006082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P04AtanSeries.hi) = q11EdgeS002G006082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e0a47f94e6fef9ec : q11EdgeS002G006082P04AtanPositive.lo = N3.frac (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25be705c83a85671 : q11EdgeS002G006082P04AtanPositive.hi = N3.frac (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P04AtanPositive_exact : atanP q11EdgeS002G006082P04AtanMagnitude = q11EdgeS002G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P04AtanMagnitude q11EdgeS002G006082P04AtanReduced q11EdgeS002G006082P04AtanShifted q11EdgeS002G006082P04AtanPositive
    q11EdgeS002G006082P04AtanReduced_exact q11EdgeS002G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04AtanMagnitude = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (2065532512366576505219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875341766391576505218 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P04AtanShifted.lo = N3.frac (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a492721056cfb15
  have hBridge24 : q11EdgeS002G006082P04AtanShifted.hi = N3.frac (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f24aebaec4571b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (3846238546374013310183618336164282383976911498072272287053478740419925489629924671317865406711015509809588974664162201607526094901233001708764181649371 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Int) * 100000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P04AtanShifted.hi) = N3.frac (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (3846238546335694920284804275691782736530420515063103770481226020762805954018060259666259858588671158575356215344427852705741912727385268388746469746725 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Int) * 200000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P04AtanShifted.lo) = N3.frac (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P04AtanPositive.lo = N3.frac (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0a47f94e6fef9ec
  have hBridge46 : q11EdgeS002G006082P04AtanPositive.hi = N3.frac (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25be705c83a85671
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P04AtanShifted.hi) = q11EdgeS002G006082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P04AtanShifted.lo) = q11EdgeS002G006082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P04AtanValue_exact : atanI q11EdgeS002G006082P04AtanArgument = q11EdgeS002G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P04AtanArgument q11EdgeS002G006082P04AtanMagnitude q11EdgeS002G006082P04AtanPositive q11EdgeS002G006082P04AtanValue
    q11EdgeS002G006082P04AtanMagnitude_exact q11EdgeS002G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04AtanArgument = N3.frac (2065532512366576505219) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (2065532512366576505219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065532512366576505219 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P04AtanPositive.lo = N3.frac (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0a47f94e6fef9ec
  have hBridge10 : q11EdgeS002G006082P04AtanPositive.hi = N3.frac (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25be705c83a85671
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1626152326897 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3915444765351873156712647219179665685889887352601565159743940381843811354332384946596345041265155573115137923247773309276111440603821940344490361870125907117822967808 rfl
  have hInt13 : (5908309603316362403953166163383714463973467991192364343958810733135397700243366893937565338757257540668601747782682288626210264199023376488040463501224829972734483733 : Int) * 1099511627776 < ((1626152326897 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79417832630623151883490485821276820997771833090015109871137039926781542688533870401359174998906808728453102671651728460407140773267287258402847729874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P04AtanPositive.lo) = N3.frac (1626152326897) 1099511627776 := root129_rdn_cert (1626152326897 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1626152326899 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3938556589985251464763662595366149026045592767047832880977580730159045833327109533652645816981248275313911175288345515961513091902270800390458843442384224189788717055 rfl
  have hInt17 : (5908309603320016730402394441796495640532021321377026393355074277749417691093001005607309030106446793494037576385797334431853865364181847093747450624900093920807543531 : Int) * 1099511627776 ≤ (1626152326899 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56306007997244843832475109634793480842066418643747388637496691611547063693809283345058399282814106529679850631079521775005489474818427212434366157615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS002G006082P04AtanPositive.hi) = N3.frac (1626152326899) 1099511627776 := root129_rup_cert (1626152326899 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P04AtanValue.lo = N3.frac (1626152326897) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082P04AtanValue.hi = N3.frac (1626152326899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626152326897 : Int) * 1099511627776 = (1626152326897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P04AtanPositive.lo) = q11EdgeS002G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626152326899 : Int) * 1099511627776 = (1626152326899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P04AtanPositive.hi) = q11EdgeS002G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P04 : EV := ⟨⟨((-40898385415 : Rat) / 68719476736), ((-654374165185 : Rat) / 1099511627776)⟩, ⟨((69002739319 : Rat) / 137438953472), ((138005478859 : Rat) / 274877906944)⟩, ⟨((1626152326897 : Rat) / 1099511627776), ((1626152326899 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082P04AtU_exact : edge q11EdgeS002G006082P04U q11EdgeS002G006082Y = q11EdgeS002G006082P04 := by
  refine q11Edge082_exact q11EdgeS002G006082P04U q11EdgeS002G006082Y q11EdgeS002G006082P04LogArgument q11EdgeS002G006082P04AtanArgument q11EdgeS002G006082P04LogValue q11EdgeS002G006082P04AtanValue q11EdgeS002G006082P04
    q11EdgeS002G006082P04LogArgument_exact q11EdgeS002G006082P04AtanArgument_exact q11EdgeS002G006082P04LogValue_exact q11EdgeS002G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P04U = N3.frac (2065532512366576505219) (1255518204436151405000) := rfl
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
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (2065532512366576505219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065532512366576505219 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P04LogValue.lo = N3.frac (69002739319) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G006082P04LogValue.hi = N3.frac (138005478859) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69002739319 : Int) * (137438953472 : Int) = (69002739319 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) = N3.frac (69002739319) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138005478859 : Int) * (274877906944 : Int) = (138005478859 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) = N3.frac (138005478859) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P04AtanValue.lo = N3.frac (1626152326897) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082P04AtanValue.hi = N3.frac (1626152326899) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69002739319 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68436214153 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68436214153) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172557108082749196946542428160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2065532512366576505219 : Int) * (-68436214153 : Int) * (172557108082749196946542428160000 : Int) = (-141357225356303150550625806164507 : Int) * 1255518204436151405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-141357225356303150550625806164507) (172557108082749196946542428160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1626152326897 : Int) * (4313927702068729923663560704 : Int) = (966497262879757771842421875 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.lo) = N3.frac (966497262879757771842421875) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172557108082749196946542428160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172557108082749196946542428160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-141357225356303150550625806164507 : Int) * 4313927702068729923663560704 + (966497262879757771842421875 : Int) * 172557108082749196946542428160000) * (172557108082749196946542428160000 : Int) = (-102697334841112839676928931164507 : Int) * 172557108082749196946542428160000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.lo)) = N3.frac (-102697334841112839676928931164507) (172557108082749196946542428160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138005478859 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136872428085 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136872428085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2065532512366576505219 : Int) * (-136872428085 : Int) * (69022843233099678778616971264000 : Int) = (-56542890051224723173647640935123 : Int) * 1255518204436151405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-56542890051224723173647640935123) (69022843233099678778616971264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1626152326899 : Int) * (4313927702068729923663560704 : Int) = (966497262880946464004765625 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.hi) = N3.frac (966497262880946464004765625) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56542890051224723173647640935123 : Int) * 4313927702068729923663560704 + (966497262880946464004765625 : Int) * 69022843233099678778616971264000) * (69022843233099678778616971264000 : Int) = (-41078933845129579749571390935123 : Int) * 69022843233099678778616971264000 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.hi)) = N3.frac (-41078933845129579749571390935123) (69022843233099678778616971264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172557108082749196946542428160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-654374166640 : Int) * 172557108082749196946542428160000 ≤ (-102697334841112839676928931164507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48517231549086999247121775853568 rfl
  have hInt80 : (-102697334841112839676928931164507 : Int) * 1099511627776 < ((-654374166640 : Int)+1) * 172557108082749196946542428160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124039876533662197699420652306431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.lo))) = N3.frac (-654374166640) 1099511627776 := root129_rdn_cert (-654374166640 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69022843233099678778616971264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-654374165185 : Int)-1) * 69022843233099678778616971264000 < (-41078933845129579749571390935123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62708583784194193134210674327551 rfl
  have hInt84 : (-41078933845129579749571390935123 : Int) * 1099511627776 ≤ (-654374165185 : Int) * 69022843233099678778616971264000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6314259448905485644406296936448 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.hi))) = N3.frac (-654374165185) 1099511627776 := root129_rup_cert (-654374165185 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P04.g.lo = N3.frac (-40898385415) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-654374166640 : Int) * 68719476736 = (-40898385415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.lo))) = q11EdgeS002G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P04.g.hi = N3.frac (-654374165185) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-654374165185 : Int) * 1099511627776 = (-654374165185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P04AtanValue.hi))) = q11EdgeS002G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P04.l.lo = N3.frac (69002739319) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69002739319 : Int) * 137438953472 = (69002739319 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.lo) = q11EdgeS002G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P04.l.hi = N3.frac (138005478859) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138005478859 : Int) * 274877906944 = (138005478859 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P04LogValue.hi) = q11EdgeS002G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P04.a.lo = N3.frac (1626152326897) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1626152326897 : Int) * 1099511627776 = (1626152326897 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082P04AtanValue.lo = q11EdgeS002G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P04.a.hi = N3.frac (1626152326899) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1626152326899 : Int) * 1099511627776 = (1626152326899 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082P04AtanValue.hi = q11EdgeS002G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P04_exact : edge (q11EdgeS002G006082X - pinnedEdge 4) q11EdgeS002G006082Y = q11EdgeS002G006082P04 := by
  rw [q11EdgeS002G006082P04U_exact]
  exact q11EdgeS002G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
