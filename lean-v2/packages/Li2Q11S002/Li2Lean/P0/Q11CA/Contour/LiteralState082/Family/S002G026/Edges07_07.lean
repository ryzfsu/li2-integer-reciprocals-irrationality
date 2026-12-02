/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082P07U : Rat := ((795533389174818412163 : Rat) / 629188841613222700625)
def q11EdgeS002G026082P07LogArgument : Rat := ((646602563481911316523048460545192546338569 : Rat) / 395878598410589041938309531811818375390625)
def q11EdgeS002G026082P07AtanArgument : Rat := ((795533389174818412163 : Rat) / 117171627068750000000)
theorem q11EdgeS002G026082P07U_exact : q11EdgeS002G026082X - pinnedEdge 7 = q11EdgeS002G026082P07U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (36 : Int) * 5033510732905781605000) * (629188841613222700625 : Int) = (795533389174818412163 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 7) = N3.frac (795533389174818412163) (629188841613222700625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P07U = N3.frac (795533389174818412163) (629188841613222700625) := rfl
  have hInt9 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (795533389174818412163 : Int) * 629188841613222700625 = (795533389174818412163 : Int) * 629188841613222700625 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 7) = q11EdgeS002G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P07LogArgument_exact : q11EdgeS002G026082P07U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P07LogArgument := by
  have hBridge1 : q11EdgeS002G026082P07U = N3.frac (795533389174818412163) (629188841613222700625) := rfl
  have hInt2 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (795533389174818412163 : Int) * (795533389174818412163 : Int) * (395878598410589041938309531811818375390625 : Int) = (632873373291973088805821898045192546338569 : Int) * 629188841613222700625 * 629188841613222700625 := rfl
  have hBridge6 : (q11EdgeS002G026082P07U * q11EdgeS002G026082P07U) = N3.frac (632873373291973088805821898045192546338569) (395878598410589041938309531811818375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07U ^ 2) = (q11EdgeS002G026082P07U * q11EdgeS002G026082P07U) := pow_two q11EdgeS002G026082P07U
  have hBridge8 : (q11EdgeS002G026082P07U ^ 2) = N3.frac (632873373291973088805821898045192546338569) (395878598410589041938309531811818375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((632873373291973088805821898045192546338569 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 395878598410589041938309531811818375390625) * (395878598410589041938309531811818375390625 : Int) = (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P07U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P07LogArgument = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := rfl
  have hInt23 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 = (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 := rfl
  have hBridge26 : ((q11EdgeS002G026082P07U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P07AtanArgument_exact : q11EdgeS002G026082P07U / q11EdgeS002G026082Y = q11EdgeS002G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P07U = N3.frac (795533389174818412163) (629188841613222700625) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (795533389174818412163 : Int) * 1006702146581156321 * (117171627068750000000 : Int) = (795533389174818412163 : Int) * 629188841613222700625 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P07U / q11EdgeS002G026082Y) = N3.frac (795533389174818412163) (117171627068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P07AtanArgument = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hInt10 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795533389174818412163 : Int) * 117171627068750000000 = (795533389174818412163 : Int) * 117171627068750000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P07U / q11EdgeS002G026082Y) = q11EdgeS002G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P07LogK : Int := 1
def q11EdgeS002G026082P07LogDown : Rat := ((897935680221 : Rat) / 1099511627776)
def q11EdgeS002G026082P07LogUp : Rat := ((448967840111 : Rat) / 549755813888)
def q11EdgeS002G026082P07LogY : Rat := ((-201575947555 : Rat) / 1997447307997)
theorem q11EdgeS002G026082P07LogK_exact : logRed q11EdgeS002G026082P07LogArgument = q11EdgeS002G026082P07LogK := by
  have hBridge1 : q11EdgeS002G026082P07LogArgument = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := rfl
  have hInt2 : (395878598410589041938309531811818375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26688760908013175838640359435933547091654 : Int) * 646602563481911316523048460545192546338569 + (-43591700305503426521899180426699605878997 : Int) * 395878598410589041938309531811818375390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P07LogArgument.num = (646602563481911316523048460545192546338569 : Int) ∧ q11EdgeS002G026082P07LogArgument.den = (395878598410589041938309531811818375390625 : Nat) := N3.canonical hInt2 (26688760908013175838640359435933547091654) (-43591700305503426521899180426699605878997) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646602563481911316523048460545192546338569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646602563481911316523048460545192546338569 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646602563481911316523048460545192546338569 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395878598410589041938309531811818375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395878598410589041938309531811818375390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395878598410589041938309531811818375390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646602563481911316523048460545192546338569 : Int) * 1 * (395878598410589041938309531811818375390625 : Int) = (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P07LogArgument / pow2z (0 : Int)) = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395878598410589041938309531811818375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395878598410589041938309531811818375390624 rfl
  have hInt41 : (4 : Int) * 395878598410589041938309531811818375390625 < (646602563481911316523048460545192546338569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356293296803377781815907254388304137453206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646602563481911316523048460545192546338569 : Int) - (Nat.log2 395878598410589041938309531811818375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G026082P07LogDown_exact : rdn (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK) = q11EdgeS002G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogArgument = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := rfl
  have hInt10 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791757196821178083876619063623636750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646602563481911316523048460545192546338569 : Int) * 1 * (791757196821178083876619063623636750781250 : Int) = (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK) = N3.frac (646602563481911316523048460545192546338569) (791757196821178083876619063623636750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791757196821178083876619063623636750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897935680221 : Int) * 791757196821178083876619063623636750781250 ≤ (646602563481911316523048460545192546338569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633964317602845943189226089486338077836294 rfl
  have hInt18 : (646602563481911316523048460545192546338569 : Int) * 1099511627776 < ((897935680221 : Int)+1) * 791757196821178083876619063623636750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157792879218332140687392974137298672944955 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK)) = N3.frac (897935680221) 1099511627776 := root129_rdn_cert (897935680221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P07LogDown = N3.frac (897935680221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897935680221 : Int) * 1099511627776 = (897935680221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK)) = q11EdgeS002G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P07LogUp_exact : rup (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK) = q11EdgeS002G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogArgument = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := rfl
  have hInt10 : (395878598410589041938309531811818375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791757196821178083876619063623636750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646602563481911316523048460545192546338569 : Int) * 1 * (791757196821178083876619063623636750781250 : Int) = (646602563481911316523048460545192546338569 : Int) * 395878598410589041938309531811818375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK) = N3.frac (646602563481911316523048460545192546338569) (791757196821178083876619063623636750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791757196821178083876619063623636750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897935680222 : Int)-1) * 791757196821178083876619063623636750781250 < (646602563481911316523048460545192546338569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633964317602845943189226089486338077836293 rfl
  have hInt18 : (646602563481911316523048460545192546338569 : Int) * 1099511627776 ≤ (897935680222 : Int) * 791757196821178083876619063623636750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157792879218332140687392974137298672944956 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK)) = N3.frac (897935680222) 1099511627776 := root129_rup_cert (897935680222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P07LogUp = N3.frac (448967840111) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897935680222 : Int) * 549755813888 = (448967840111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P07LogArgument / pow2z q11EdgeS002G026082P07LogK)) = q11EdgeS002G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P07LogY_exact : logCoordinate q11EdgeS002G026082P07LogDown = q11EdgeS002G026082P07LogY := by
  have hBridge1 : q11EdgeS002G026082P07LogDown = N3.frac (897935680221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897935680221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201575947555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P07LogDown - (1 : Rat)) = N3.frac (-201575947555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897935680221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997447307997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P07LogDown + (1 : Rat)) = N3.frac (1997447307997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201575947555 : Int) * 1099511627776 * (1997447307997 : Int) = (-201575947555 : Int) * 1099511627776 * (1997447307997 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P07LogDown - (1 : Rat)) / (q11EdgeS002G026082P07LogDown + (1 : Rat))) = N3.frac (-201575947555) (1997447307997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P07LogDown = ((q11EdgeS002G026082P07LogDown - (1 : Rat)) / (q11EdgeS002G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P07LogDown = N3.frac (-201575947555) (1997447307997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt23 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201575947555 : Int) * 1997447307997 = (-201575947555 : Int) * 1997447307997 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P07LogDown = q11EdgeS002G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P07LogH0 : Rat := ((703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732 : Rat) / 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957)
def q11EdgeS002G026082P07LogH1 : Rat := ((58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151 : Rat) / 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773)
def q11EdgeS002G026082P07LogH2 : Rat := ((44336160621627668105995034712097510713946530280576988285132241915043819903072 : Rat) / 220067154753450369805936176488397495782374732183799405913158074979191805765985)
def q11EdgeS002G026082P07LogH3 : Rat := ((1588515551340469647316236425187563265405610690482719 : Rat) / 11031499787997147233519727171905601461542206288104133)
def q11EdgeS002G026082P07LogH4 : Rat := ((44253448994163348975974324 : Rat) / 394989779074221755835048891)
def q11EdgeS002G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P07LogP1 : Rat := ((40632862632696110478025 : Rat) / 3989795748224462180152009)
def q11EdgeS002G026082P07LogP2 : Rat := ((1651029525727551890285055929121216194007900625 : Rat) / 15918470112549996007964974274034056943062346736081)
def q11EdgeS002G026082P07LogP3 : Rat := ((67086055921413024767992208072678828724231317941312155844695446265625 : Rat) / 63511444373290150016143196677748195030988378696623205169742590181584936729)
def q11EdgeS002G026082P07LogP4 : Rat := ((2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625 : Rat) / 253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561)
def q11EdgeS002G026082P07LogP5 : Rat := ((110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625 : Rat) / 1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049)
def q11EdgeS002G026082P07LogP6 : Rat := ((4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625 : Rat) / 4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441)
theorem q11EdgeS002G026082P07LogH6_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 6 0 = q11EdgeS002G026082P07LogH6 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P07LogH5_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 5 1 = q11EdgeS002G026082P07LogH5 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3989795748224462180152009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH6)) = q11EdgeS002G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 5 0 q11EdgeS002G026082P07LogH6 q11EdgeS002G026082P07LogH5 q11EdgeS002G026082P07LogH6_exact hBridge32
theorem q11EdgeS002G026082P07LogH4_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 4 2 = q11EdgeS002G026082P07LogH4 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH4 = N3.frac (44253448994163348975974324) (394989779074221755835048891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43887753230469083981672099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (1 : Int) * (43887753230469083981672099 : Int) = (40632862632696110478025 : Int) * 3989795748224462180152009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH5) = N3.frac (40632862632696110478025) (43887753230469083981672099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43887753230469083981672099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394989779074221755835048891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43887753230469083981672099 + (40632862632696110478025 : Int) * 9) * (394989779074221755835048891 : Int) = (44253448994163348975974324 : Int) * 9 * 43887753230469083981672099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH5)) = N3.frac (44253448994163348975974324) (394989779074221755835048891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394989779074221755835048891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394989779074221755835048891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44253448994163348975974324 : Int) * 394989779074221755835048891 = (44253448994163348975974324 : Int) * 394989779074221755835048891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH5)) = q11EdgeS002G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 4 1 q11EdgeS002G026082P07LogH5 q11EdgeS002G026082P07LogH4 q11EdgeS002G026082P07LogH5_exact hBridge32
theorem q11EdgeS002G026082P07LogH3_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 3 3 = q11EdgeS002G026082P07LogH3 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH3 = N3.frac (1588515551340469647316236425187563265405610690482719) (11031499787997147233519727171905601461542206288104133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH4 = N3.frac (44253448994163348975974324) (394989779074221755835048891) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394989779074221755835048891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1575928541142449604788532453129371637363172326872019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (44253448994163348975974324 : Int) * (1575928541142449604788532453129371637363172326872019 : Int) = (1798144314002863218243424579741661148919766230100 : Int) * 3989795748224462180152009 * 394989779074221755835048891 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH4) = N3.frac (1798144314002863218243424579741661148919766230100) (1575928541142449604788532453129371637363172326872019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1575928541142449604788532453129371637363172326872019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11031499787997147233519727171905601461542206288104133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1575928541142449604788532453129371637363172326872019 + (1798144314002863218243424579741661148919766230100 : Int) * 7) * (11031499787997147233519727171905601461542206288104133 : Int) = (1588515551340469647316236425187563265405610690482719 : Int) * 7 * 1575928541142449604788532453129371637363172326872019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH4)) = N3.frac (1588515551340469647316236425187563265405610690482719) (11031499787997147233519727171905601461542206288104133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11031499787997147233519727171905601461542206288104133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11031499787997147233519727171905601461542206288104133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1588515551340469647316236425187563265405610690482719 : Int) * 11031499787997147233519727171905601461542206288104133 = (1588515551340469647316236425187563265405610690482719 : Int) * 11031499787997147233519727171905601461542206288104133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH4)) = q11EdgeS002G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 3 2 q11EdgeS002G026082P07LogH4 q11EdgeS002G026082P07LogH3 q11EdgeS002G026082P07LogH4_exact hBridge32
theorem q11EdgeS002G026082P07LogH2_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 2 4 = q11EdgeS002G026082P07LogH2 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH2 = N3.frac (44336160621627668105995034712097510713946530280576988285132241915043819903072) (220067154753450369805936176488397495782374732183799405913158074979191805765985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH3 = N3.frac (1588515551340469647316236425187563265405610690482719) (11031499787997147233519727171905601461542206288104133) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11031499787997147233519727171905601461542206288104133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44013430950690073961187235297679499156474946436759881182631614995838361153197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (1588515551340469647316236425187563265405610690482719 : Int) * (44013430950690073961187235297679499156474946436759881182631614995838361153197 : Int) = (64545934187518828961559882883602311494316768763421420500125383841091749975 : Int) * 3989795748224462180152009 * 11031499787997147233519727171905601461542206288104133 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH3) = N3.frac (64545934187518828961559882883602311494316768763421420500125383841091749975) (44013430950690073961187235297679499156474946436759881182631614995838361153197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44013430950690073961187235297679499156474946436759881182631614995838361153197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220067154753450369805936176488397495782374732183799405913158074979191805765985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44013430950690073961187235297679499156474946436759881182631614995838361153197 + (64545934187518828961559882883602311494316768763421420500125383841091749975 : Int) * 5) * (220067154753450369805936176488397495782374732183799405913158074979191805765985 : Int) = (44336160621627668105995034712097510713946530280576988285132241915043819903072 : Int) * 5 * 44013430950690073961187235297679499156474946436759881182631614995838361153197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH3)) = N3.frac (44336160621627668105995034712097510713946530280576988285132241915043819903072) (220067154753450369805936176488397495782374732183799405913158074979191805765985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220067154753450369805936176488397495782374732183799405913158074979191805765985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220067154753450369805936176488397495782374732183799405913158074979191805765985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44336160621627668105995034712097510713946530280576988285132241915043819903072 : Int) * 220067154753450369805936176488397495782374732183799405913158074979191805765985 = (44336160621627668105995034712097510713946530280576988285132241915043819903072 : Int) * 220067154753450369805936176488397495782374732183799405913158074979191805765985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH3)) = q11EdgeS002G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 2 3 q11EdgeS002G026082P07LogH3 q11EdgeS002G026082P07LogH2 q11EdgeS002G026082P07LogH3_exact hBridge32
theorem q11EdgeS002G026082P07LogH1_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 1 5 = q11EdgeS002G026082P07LogH1 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH1 = N3.frac (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151) (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH2 = N3.frac (44336160621627668105995034712097510713946530280576988285132241915043819903072) (220067154753450369805936176488397495782374732183799405913158074979191805765985) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (220067154753450369805936176488397495782374732183799405913158074979191805765985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (44336160621627668105995034712097510713946530280576988285132241915043819903072 : Int) * (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) = (360301024839949526473099655665912014282130455583442212183590843675229275660378645143410691817198560 : Int) * 3989795748224462180152009 * 220067154753450369805936176488397495782374732183799405913158074979191805765985 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH2) = N3.frac (360301024839949526473099655665912014282130455583442212183590843675229275660378645143410691817198560) (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 + (360301024839949526473099655665912014282130455583442212183590843675229275660378645143410691817198560 : Int) * 3) * (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) = (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151 : Int) * 3 * 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH2)) = N3.frac (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151) (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151 : Int) * 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 = (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151 : Int) * 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH2)) = q11EdgeS002G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 1 4 q11EdgeS002G026082P07LogH2 q11EdgeS002G026082P07LogH1 q11EdgeS002G026082P07LogH2_exact hBridge32
theorem q11EdgeS002G026082P07LogH0_exact : hsum (q11EdgeS002G026082P07LogY ^ 2) 0 6 = q11EdgeS002G026082P07LogH0 := by
  have hBridge1 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt2 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge6 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge8 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P07LogH0 = N3.frac (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732) (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P07LogH1 = N3.frac (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151) (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773) := rfl
  have hInt19 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40632862632696110478025 : Int) * (58895167582118018000910483840209228573325306366999380685284852230498174022957373925920846035149306151 : Int) * (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) = (2393079254093818548302049597760456774549858596877794781193214939445963696571121360526410775939215031515535858889019682831775 : Int) * 3989795748224462180152009 * 175604599671834205423312152553629949677129527734247815419303784160468834241890985842332306029996322773 := rfl
  have hBridge23 : ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH1) = N3.frac (2393079254093818548302049597760456774549858596877794781193214939445963696571121360526410775939215031515535858889019682831775) (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 + (2393079254093818548302049597760456774549858596877794781193214939445963696571121360526410775939215031515535858889019682831775 : Int) * 1) * (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) = (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732 : Int) * 1 * 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH1)) = N3.frac (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732) (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732 : Int) * 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 = (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732 : Int) * 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P07LogY ^ 2) * q11EdgeS002G026082P07LogH1)) = q11EdgeS002G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 0 5 q11EdgeS002G026082P07LogH1 q11EdgeS002G026082P07LogH0 q11EdgeS002G026082P07LogH1_exact hBridge32
theorem q11EdgeS002G026082P07LogP0_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P07LogP0 := by
  have hBridge1 : q11EdgeS002G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P07LogP1_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P07LogP1 := by
  have hBridge1 : q11EdgeS002G026082P07LogP1 = N3.frac (40632862632696110478025) (3989795748224462180152009) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40632862632696110478025 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP0 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40632862632696110478025 : Int) * 3989795748224462180152009 = (40632862632696110478025 : Int) * 3989795748224462180152009 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP0 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 0 q11EdgeS002G026082P07LogP0 q11EdgeS002G026082P07LogP1 q11EdgeS002G026082P07LogP0_exact hBridge19
theorem q11EdgeS002G026082P07LogP2_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P07LogP2 := by
  have hBridge1 : q11EdgeS002G026082P07LogP2 = N3.frac (1651029525727551890285055929121216194007900625) (15918470112549996007964974274034056943062346736081) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP1 = N3.frac (40632862632696110478025) (3989795748224462180152009) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15918470112549996007964974274034056943062346736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40632862632696110478025 : Int) * (40632862632696110478025 : Int) * (15918470112549996007964974274034056943062346736081 : Int) = (1651029525727551890285055929121216194007900625 : Int) * 3989795748224462180152009 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP1 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (1651029525727551890285055929121216194007900625) (15918470112549996007964974274034056943062346736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15918470112549996007964974274034056943062346736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15918470112549996007964974274034056943062346736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1651029525727551890285055929121216194007900625 : Int) * 15918470112549996007964974274034056943062346736081 = (1651029525727551890285055929121216194007900625 : Int) * 15918470112549996007964974274034056943062346736081 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP1 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 1 q11EdgeS002G026082P07LogP1 q11EdgeS002G026082P07LogP2 q11EdgeS002G026082P07LogP1_exact hBridge19
theorem q11EdgeS002G026082P07LogP3_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P07LogP3 := by
  have hBridge1 : q11EdgeS002G026082P07LogP3 = N3.frac (67086055921413024767992208072678828724231317941312155844695446265625) (63511444373290150016143196677748195030988378696623205169742590181584936729) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP2 = N3.frac (1651029525727551890285055929121216194007900625) (15918470112549996007964974274034056943062346736081) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (15918470112549996007964974274034056943062346736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63511444373290150016143196677748195030988378696623205169742590181584936729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651029525727551890285055929121216194007900625 : Int) * (40632862632696110478025 : Int) * (63511444373290150016143196677748195030988378696623205169742590181584936729 : Int) = (67086055921413024767992208072678828724231317941312155844695446265625 : Int) * 15918470112549996007964974274034056943062346736081 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP2 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (67086055921413024767992208072678828724231317941312155844695446265625) (63511444373290150016143196677748195030988378696623205169742590181584936729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63511444373290150016143196677748195030988378696623205169742590181584936729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63511444373290150016143196677748195030988378696623205169742590181584936729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67086055921413024767992208072678828724231317941312155844695446265625 : Int) * 63511444373290150016143196677748195030988378696623205169742590181584936729 = (67086055921413024767992208072678828724231317941312155844695446265625 : Int) * 63511444373290150016143196677748195030988378696623205169742590181584936729 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP2 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 2 q11EdgeS002G026082P07LogP2 q11EdgeS002G026082P07LogP3 q11EdgeS002G026082P07LogP2_exact hBridge19
theorem q11EdgeS002G026082P07LogP4_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P07LogP4 := by
  have hBridge1 : q11EdgeS002G026082P07LogP4 = N3.frac (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625) (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP3 = N3.frac (67086055921413024767992208072678828724231317941312155844695446265625) (63511444373290150016143196677748195030988378696623205169742590181584936729) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (63511444373290150016143196677748195030988378696623205169742590181584936729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67086055921413024767992208072678828724231317941312155844695446265625 : Int) * (40632862632696110478025 : Int) * (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 : Int) = (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625 : Int) * 63511444373290150016143196677748195030988378696623205169742590181584936729 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP3 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625) (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625 : Int) * 253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 = (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625 : Int) * 253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP3 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 3 q11EdgeS002G026082P07LogP3 q11EdgeS002G026082P07LogP4 q11EdgeS002G026082P07LogP3_exact hBridge19
theorem q11EdgeS002G026082P07LogP5_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P07LogP5 := by
  have hBridge1 : q11EdgeS002G026082P07LogP5 = N3.frac (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625) (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP4 = N3.frac (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625) (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2725898494824144929189707763568228540487294675107175629902088557687872253385504919875390625 : Int) * (40632862632696110478025 : Int) * (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 : Int) = (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625 : Int) * 253397690724147482573322009456897474281572190092709690359745720289276817087865780436265953867238561 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP4 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625) (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625 : Int) * 1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 = (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625 : Int) * 1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP4 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 4 q11EdgeS002G026082P07LogP4 q11EdgeS002G026082P07LogP5 q11EdgeS002G026082P07LogP4_exact hBridge19
theorem q11EdgeS002G026082P07LogP6_exact : (q11EdgeS002G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P07LogP6 := by
  have hBridge1 : q11EdgeS002G026082P07LogP6 = N3.frac (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625) (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441) := rfl
  have hBridge2 : q11EdgeS002G026082P07LogP5 = N3.frac (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625) (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049) := rfl
  have hBridge3 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hInt4 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge8 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge10 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge9.trans hBridge8
  have hInt11 : (1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110761059090862570408904426140261891692409628123955996010037529070269094154015505892306231577346072491402353515625 : Int) * (40632862632696110478025 : Int) * (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 : Int) = (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625 : Int) * 1011005029061100865001370903715152134923720007236210004179361591420430190755836525361771772049507563662594777363528046419049 * 3989795748224462180152009 := rfl
  have hBridge15 : (q11EdgeS002G026082P07LogP5 * (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625) (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625 : Int) * 4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 = (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625 : Int) * 4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 := rfl
  have hBridge19 : (q11EdgeS002G026082P07LogP5 * (q11EdgeS002G026082P07LogY ^ 2)) = q11EdgeS002G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07LogY ^ 2) 5 q11EdgeS002G026082P07LogP5 q11EdgeS002G026082P07LogP6 q11EdgeS002G026082P07LogP5_exact hBridge19
def q11EdgeS002G026082P07LogPositive : QI := ⟨((134861762883 : Rat) / 274877906944), ((539447051535 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P07LogPositive_exact : logPos q11EdgeS002G026082P07LogArgument q11EdgeS002G026082P07LogK = q11EdgeS002G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P07LogArgument q11EdgeS002G026082P07LogK q11EdgeS002G026082P07LogDown q11EdgeS002G026082P07LogUp q11EdgeS002G026082P07LogY q11EdgeS002G026082P07LogH0 q11EdgeS002G026082P07LogP6 q11EdgeS002G026082P07LogPositive
    q11EdgeS002G026082P07LogDown_exact q11EdgeS002G026082P07LogUp_exact q11EdgeS002G026082P07LogY_exact q11EdgeS002G026082P07LogH0_exact q11EdgeS002G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07LogDown = N3.frac (897935680221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P07LogUp = N3.frac (448967840111) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082P07LogY = N3.frac (-201575947555) (1997447307997) := rfl
  have hBridge7 : q11EdgeS002G026082P07LogH0 = N3.frac (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732) (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957) := rfl
  have hBridge8 : q11EdgeS002G026082P07LogP6 = N3.frac (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625) (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897935680221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897935680220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997447307997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997447307996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201575947555 : Int) * 1 < (0 : Int) * 1997447307997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201575947554 rfl
  have hBridge16 : q11EdgeS002G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082P07LogY) = N3.frac (201575947555) (1997447307997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201575947555) (1997447307997))
  have hInt18 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201575947555 : Int) * (703019564393436717994252085872360886276687823611571327677490797793804085890365833436234248806247956649693716571813955851232732 : Int) * (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) = (-141711834842310345252620683253256374436142943951433192639059605010078962121381098720506220374063059465944574118493004355885174567731370260 : Int) * 1997447307997 * 700626485139342899445950036274600429502137965014693532896297582854358122193794712075707838030308741618178180712924936168400957 := rfl
  have hBridge22 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0) = N3.frac (-141711834842310345252620683253256374436142943951433192639059605010078962121381098720506220374063059465944574118493004355885174567731370260) (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141711834842310345252620683253256374436142943951433192639059605010078962121381098720506220374063059465944574118493004355885174567731370260 : Int) * (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) = (-283423669684620690505241366506512748872285887902866385278119210020157924242762197441012440748126118931889148236986008711770349135462740520 : Int) * 1 * 1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) = N3.frac (-283423669684620690505241366506512748872285887902866385278119210020157924242762197441012440748126118931889148236986008711770349135462740520) (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8057110329926683403829528152321895492974105115842093419286747429900873778941817065681891679603239788233438581943965201724278545407548115981579735451573915169677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201575947555 : Int) * (4500538899090955563605737232770974089439178427759601896786074504213562995094481155067001160139839141700858555724739285633371758056640625 : Int) * (8057110329926683403829528152321895492974105115842093419286747429900873778941817065681891679603239788233438581943965201724278545407548115981579735451573915169677 : Int) = (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 1997447307997 * 4033703566381529056349291562634273688516246926153028793721354333859623315752265108376590264942483057995273050335679253309887853706265466874933219441 := rfl
  have hBridge32 : ((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) = N3.frac (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875) (8057110329926683403829528152321895492974105115842093419286747429900873778941817065681891679603239788233438581943965201724278545407548115981579735451573915169677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997447307997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201575947555 : Int) * (-201575947555 : Int) * (3989795748224462180152009 : Int) = (40632862632696110478025 : Int) * 1997447307997 * 1997447307997 := rfl
  have hBridge37 : (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) = N3.frac (40632862632696110478025) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082P07LogY ^ 2) = (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogY) := pow_two q11EdgeS002G026082P07LogY
  have hBridge39 : (q11EdgeS002G026082P07LogY ^ 2) = N3.frac (40632862632696110478025) (3989795748224462180152009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3989795748224462180152009 - (40632862632696110478025 : Int) * 1) * (3989795748224462180152009 : Int) = (3949162885591766069673984 : Int) * 1 * 3989795748224462180152009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2)) = N3.frac (3949162885591766069673984) (3989795748224462180152009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8057110329926683403829528152321895492974105115842093419286747429900873778941817065681891679603239788233438581943965201724278545407548115981579735451573915169677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3989795748224462180152009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7975055137653224327259292677446634600346726810344378569577552036682650028018283693068961692037898842518612288625094179575959032828369944024367509421892254564352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3949162885591766069673984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 3989795748224462180152009 * (7975055137653224327259292677446634600346726810344378569577552036682650028018283693068961692037898842518612288625094179575959032828369944024367509421892254564352 : Int) = (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 8057110329926683403829528152321895492974105115842093419286747429900873778941817065681891679603239788233438581943965201724278545407548115981579735451573915169677 * (3949162885591766069673984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))) = N3.frac (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875) (7975055137653224327259292677446634600346726810344378569577552036682650028018283693068961692037898842518612288625094179575959032828369944024367509421892254564352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7975055137653224327259292677446634600346726810344378569577552036682650028018283693068961692037898842518612288625094179575959032828369944024367509421892254564352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * (3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 : Int) = (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 1 * 7975055137653224327259292677446634600346726810344378569577552036682650028018283693068961692037898842518612288625094179575959032828369944024367509421892254564352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2)))) = N3.frac (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875) (3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448967840111 : Int) * 1099511627776 - (897935680221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897935680221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897935680221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897935680221 : Int) = (1 : Int) * 1099511627776 * (897935680221 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) / q11EdgeS002G026082P07LogDown) = N3.frac (1) (897935680221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-283423669684620690505241366506512748872285887902866385278119210020157924242762197441012440748126118931889148236986008711770349135462740520 : Int) * 3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 - (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129) * (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) = (-186547706202996929508840439608490295678066555786676346088845447326150658515469981651598090827317328118541187540019475512848325140410700076818517465122431370558405 : Int) * 1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 * 3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) = N3.frac (-186547706202996929508840439608490295678066555786676346088845447326150658515469981651598090827317328118541187540019475512848325140410700076818517465122431370558405) (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186547706202996929508840439608490295678066555786676346088845447326150658515469981651598090827317328118541187540019475512848325140410700076818517465122431370558405 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) * (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Int) = (215493793672705064934131565871942583472096971091793628901714318148459717376309815158417010030398696477901853086196292043820754081267910593268003127953618418419127158475005240951 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogK : Rat) * L2.lo)) = N3.frac (215493793672705064934131565871942583472096971091793628901714318148459717376309815158417010030398696477901853086196292043820754081267910593268003127953618418419127158475005240951) (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-283423669684620690505241366506512748872285887902866385278119210020157924242762197441012440748126118931889148236986008711770349135462740520 : Int) * 3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 + (907200393092395895864225555130152700379055710116356868094228277315675800818853855583721648367472371293628477727243091256880710459843539344482421875 : Int) * 1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129) * (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) = (-186547706202577802927231752704601023471596425239101222350771690453091125051350139431619780346037648716995415304481819156138338832250021188586069749945280491652155 : Int) * 1399464486652980599931809562760865126575865457174691363833674969440655694495367227573676329131913094840006644704514900013505551415768553129 * 3987527568826612163629646338723317300173363405172189284788776018341325014009141846534480846018949421259306144312547089787979516414184972012183754710946127282176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) = N3.frac (-186547706202577802927231752704601023471596425239101222350771690453091125051350139431619780346037648716995415304481819156138338832250021188586069749945280491652155) (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897935680221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-186547706202577802927231752704601023471596425239101222350771690453091125051350139431619780346037648716995415304481819156138338832250021188586069749945280491652155 : Int) * 897935680221 + (1 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) * (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) = (-186547706201551984610075404087618908160294797473800274280122280240131676103767604499028203690517370655920488573857482108001193986749824273105293654475321072911419 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 * 897935680221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) / q11EdgeS002G026082P07LogDown)) = N3.frac (-186547706201551984610075404087618908160294797473800274280122280240131676103767604499028203690517370655920488573857482108001193986749824273105293654475321072911419) (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-186547706201551984610075404087618908160294797473800274280122280240131676103767604499028203690517370655920488573857482108001193986749824273105293654475321072911419 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656) * (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Int) = (215493793673394068353858011255620225782988221042737174293304061778207946468187077470737115208772066280934806368358181463928610294359319409345353305212485217860369589800073025929 : Int) * 921118868398947409798448304245086296340046946594775724786207260236846078236111766549465075430377316310899719336198377741023268291676728534814447338228555402182656 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) / q11EdgeS002G026082P07LogDown)) + ((q11EdgeS002G026082P07LogK : Rat) * L2.hi)) = N3.frac (215493793673394068353858011255620225782988221042737174293304061778207946468187077470737115208772066280934806368358181463928610294359319409345353305212485217860369589800073025929) (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539447051532 : Int) * 439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 ≤ (215493793672705064934131565871942583472096971091793628901714318148459717376309815158417010030398696477901853086196292043820754081267910593268003127953618418419127158475005240951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400838275217910954711870044766023514899486361916373419970500354300308907958967824051060420767146817647733189984564295501158634264522758539489712853912051331982526288165104254976 rfl
  have hInt115 : (215493793672705064934131565871942583472096971091793628901714318148459717376309815158417010030398696477901853086196292043820754081267910593268003127953618418419127158475005240951 : Int) * 1099511627776 < ((539447051532 : Int)+1) * 439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38385428356721408511419590055432581911830579628529250311008692367193532606194723322456174801690022176418668982357690955246656478197239121535547755823702396017473711834895745023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogK : Rat) * L2.lo))) = N3.frac (539447051532) 1099511627776 := root129_rdn_cert (539447051532 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539447051535 : Int)-1) * 439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 < (215493793673394068353858011255620225782988221042737174293304061778207946468187077470737115208772066280934806368358181463928610294359319409345353305212485217860369589800073025929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279958139635300740707056133629039808154070219413950438138484286828630971450259273148857893652640103037810332705222012930238081225367055740097964017244336810047699142864644603903 rfl
  have hInt119 : (215493793673394068353858011255620225782988221042737174293304061778207946468187077470737115208772066280934806368358181463928610294359319409345353305212485217860369589800073025929 : Int) * 1099511627776 ≤ (539447051535 : Int) * 439223703574632363223289634821456096811316941544902670281509046667502440565162547373516595568836839824151858966921986456405290742719997661025260609735753728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159265563939331622516233501192416288657246722130952232143024759838871469114903274224658701916196736786341526261699973526167209517352941920927296592491416917952300857135355396096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) / q11EdgeS002G026082P07LogDown)) + ((q11EdgeS002G026082P07LogK : Rat) * L2.hi))) = N3.frac (539447051535) 1099511627776 := root129_rup_cert (539447051535 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082P07LogPositive.lo = N3.frac (134861762883) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G026082P07LogPositive.hi = N3.frac (539447051535) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539447051532 : Int) * 274877906944 = (134861762883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogK : Rat) * L2.lo))) = q11EdgeS002G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539447051535 : Int) * 1099511627776 = (539447051535 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082P07LogY * q11EdgeS002G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P07LogY) * q11EdgeS002G026082P07LogP6) / ((1 : Rat) - (q11EdgeS002G026082P07LogY ^ 2))))) + ((q11EdgeS002G026082P07LogUp - q11EdgeS002G026082P07LogDown) / q11EdgeS002G026082P07LogDown)) + ((q11EdgeS002G026082P07LogK : Rat) * L2.hi))) = q11EdgeS002G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082P07LogValue : QI := ⟨((134861762883 : Rat) / 274877906944), ((539447051535 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P07LogValue_exact : logI q11EdgeS002G026082P07LogArgument = q11EdgeS002G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P07LogArgument q11EdgeS002G026082P07LogK q11EdgeS002G026082P07LogPositive q11EdgeS002G026082P07LogValue q11EdgeS002G026082P07LogK_exact q11EdgeS002G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07LogArgument = N3.frac (646602563481911316523048460545192546338569) (395878598410589041938309531811818375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395878598410589041938309531811818375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395878598410589041938309531811818375390624 rfl
  have hInt7 : (0 : Int) * 395878598410589041938309531811818375390625 < (646602563481911316523048460545192546338569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646602563481911316523048460545192546338568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P07LogPositive.lo = N3.frac (134861762883) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G026082P07LogPositive.hi = N3.frac (539447051535) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082P07LogValue.lo = N3.frac (134861762883) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G026082P07LogValue.hi = N3.frac (539447051535) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134861762883 : Int) * 274877906944 = (134861762883 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G026082P07LogPositive.lo = q11EdgeS002G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539447051535 : Int) * 1099511627776 = (539447051535 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082P07LogPositive.hi = q11EdgeS002G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P07AtanMagnitude : Rat := ((795533389174818412163 : Rat) / 117171627068750000000)
def q11EdgeS002G026082P07AtanReduced : Rat := ((117171627068750000000 : Rat) / 795533389174818412163)
def q11EdgeS002G026082P07AtanRatio : Rat := ((-326846880899818412163 : Rat) / 3299305183768023648652)
def q11EdgeS002G026082P07AtanDown : Rat := ((-54461761801 : Rat) / 549755813888)
def q11EdgeS002G026082P07AtanUp : Rat := ((-108923523601 : Rat) / 1099511627776)
def q11EdgeS002G026082P07AtanIndex : Nat := 1
theorem q11EdgeS002G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P07AtanArgument = q11EdgeS002G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P07AtanArgument = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117171627068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117171627068749999999 rfl
  have hInt5 : (0 : Int) * 117171627068750000000 ≤ (795533389174818412163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795533389174818412163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P07AtanMagnitude = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hInt8 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795533389174818412163 : Int) * 117171627068750000000 = (795533389174818412163 : Int) * 117171627068750000000 := rfl
  have hBridge11 : q11EdgeS002G026082P07AtanArgument = q11EdgeS002G026082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P07AtanMagnitude = q11EdgeS002G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P07AtanMagnitude = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117171627068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117171627068749999999 rfl
  have hInt5 : (1 : Int) * 117171627068750000000 < (795533389174818412163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678361762106068412162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117171627068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117171627068750000000 * (795533389174818412163 : Int) = (117171627068750000000 : Int) * 1 * (795533389174818412163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P07AtanMagnitude) = N3.frac (117171627068750000000) (795533389174818412163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P07AtanReduced = N3.frac (117171627068750000000) (795533389174818412163) := rfl
  have hInt14 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117171627068750000000 : Int) * 795533389174818412163 = (117171627068750000000 : Int) * 795533389174818412163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P07AtanMagnitude) = q11EdgeS002G026082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P07AtanIndex_exact : atIdx q11EdgeS002G026082P07AtanReduced = q11EdgeS002G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P07AtanReduced = N3.frac (117171627068750000000) (795533389174818412163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (795533389174818412163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795533389174818412162 rfl
  have hInt12 : (1 : Int) * 795533389174818412163 ≤ (117171627068750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141839627375181587837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G026082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (795533389174818412163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795533389174818412162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117171627068750000000 : Int) * 8 < (3 : Int) * 795533389174818412163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1449227150974455236488 rfl
  have hBridge25 : q11EdgeS002G026082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G026082P07AtanIndex]
theorem q11EdgeS002G026082P07AtanRatio_exact : (q11EdgeS002G026082P07AtanReduced - (q11EdgeS002G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P07AtanReduced * ((q11EdgeS002G026082P07AtanIndex : Rat) / 4)) = q11EdgeS002G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P07AtanReduced = N3.frac (117171627068750000000) (795533389174818412163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G026082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G026082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3182133556699273648652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117171627068750000000 : Int) * 4 - (1 : Int) * 795533389174818412163) * (3182133556699273648652 : Int) = (-326846880899818412163 : Int) * 795533389174818412163 * 4 := rfl
  have hBridge16 : (q11EdgeS002G026082P07AtanReduced - ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-326846880899818412163) (3182133556699273648652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117171627068750000000 : Int) * (1 : Int) * (795533389174818412163 : Int) = (29292906767187500000 : Int) * 795533389174818412163 * 4 := rfl
  have hBridge22 : (q11EdgeS002G026082P07AtanReduced * ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (29292906767187500000) (795533389174818412163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 795533389174818412163 + (29292906767187500000 : Int) * 1) * (795533389174818412163 : Int) = (824826295942005912163 : Int) * 1 * 795533389174818412163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P07AtanReduced * ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (824826295942005912163) (795533389174818412163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3182133556699273648652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (795533389174818412163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3299305183768023648652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (824826295942005912163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-326846880899818412163 : Int) * 795533389174818412163 * (3299305183768023648652 : Int) = (-326846880899818412163 : Int) * 3182133556699273648652 * (824826295942005912163 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P07AtanReduced - ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P07AtanReduced * ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-326846880899818412163) (3299305183768023648652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P07AtanRatio = N3.frac (-326846880899818412163) (3299305183768023648652) := rfl
  have hInt35 : (3299305183768023648652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3299305183768023648652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-326846880899818412163 : Int) * 3299305183768023648652 = (-326846880899818412163 : Int) * 3299305183768023648652 := rfl
  have hBridge38 : ((q11EdgeS002G026082P07AtanReduced - ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P07AtanReduced * ((q11EdgeS002G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P07AtanDown_exact : rdn q11EdgeS002G026082P07AtanRatio = q11EdgeS002G026082P07AtanDown := by
  have hBridge1 : q11EdgeS002G026082P07AtanRatio = N3.frac (-326846880899818412163) (3299305183768023648652) := rfl
  have hInt2 : 0 < (3299305183768023648652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108923523602 : Int) * 3299305183768023648652 ≤ (-326846880899818412163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2689525246684470445016 rfl
  have hInt4 : (-326846880899818412163 : Int) * 1099511627776 < ((-108923523602 : Int)+1) * 3299305183768023648652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609779937083553203635 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P07AtanRatio) = N3.frac (-108923523602) 1099511627776 := root129_rdn_cert (-108923523602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108923523602 : Int) * 549755813888 = (-54461761801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P07AtanRatio) = q11EdgeS002G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P07AtanUp_exact : rup q11EdgeS002G026082P07AtanRatio = q11EdgeS002G026082P07AtanUp := by
  have hBridge1 : q11EdgeS002G026082P07AtanRatio = N3.frac (-326846880899818412163) (3299305183768023648652) := rfl
  have hInt2 : 0 < (3299305183768023648652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108923523601 : Int)-1) * 3299305183768023648652 < (-326846880899818412163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2689525246684470445015 rfl
  have hInt4 : (-326846880899818412163 : Int) * 1099511627776 ≤ (-108923523601 : Int) * 3299305183768023648652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609779937083553203636 rfl
  have hBridge5 : (rup q11EdgeS002G026082P07AtanRatio) = N3.frac (-108923523601) 1099511627776 := root129_rup_cert (-108923523601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P07AtanUp = N3.frac (-108923523601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108923523601 : Int) * 1099511627776 = (-108923523601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P07AtanRatio) = q11EdgeS002G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P07AtanH0 : Rat := ((8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G026082P07AtanH1 : Rat := ((9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G026082P07AtanH2 : Rat := ((18998544261312728230762089511593329119233580431737392182712658237359283317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G026082P07AtanH3 : Rat := ((8974569465722800821699189162023088640969781332639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G026082P07AtanH4 : Rat := ((3297851252454010465569575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P07AtanP1 : Rat := ((2966083498468862763601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G026082P07AtanP2 : Rat := ((8797651319889288216107034603687567210487201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G026082P07AtanP3 : Rat := ((26094568405206428075802210110073410616693869974182557530499170801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G026082P07AtanP4 : Rat := ((77398668746349735056601253583927967746026372758911311512540210660169556964795784814401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G026082P07AtanP5 : Rat := ((229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G026082P07AtanP6 : Rat := ((680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G026082P07AtanH6_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 6 0 = q11EdgeS002G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P07AtanH5_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 5 1 = q11EdgeS002G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2966083498468862763601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH6)) = q11EdgeS002G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 5 0 q11EdgeS002G026082P07AtanH6 q11EdgeS002G026082P07AtanH5 q11EdgeS002G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b95b8ca7cc16e5bc : q11EdgeS002G026082P07AtanH4 = N3.frac (3297851252454010465569575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanH4_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 4 2 = q11EdgeS002G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH4 = N3.frac (3297851252454010465569575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b95b8ca7cc16e5bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2966083498468862763601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2966083498468862763601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH5) = N3.frac (-2966083498468862763601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2966083498468862763601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3297851252454010465569575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH5)) = N3.frac (3297851252454010465569575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3297851252454010465569575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3297851252454010465569575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH5)) = q11EdgeS002G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 4 1 q11EdgeS002G026082P07AtanH5 q11EdgeS002G026082P07AtanH4 q11EdgeS002G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f746c83909b2a1ed : q11EdgeS002G026082P07AtanH3 = N3.frac (8974569465722800821699189162023088640969781332639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanH3_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 3 3 = q11EdgeS002G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH3 = N3.frac (8974569465722800821699189162023088640969781332639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f746c83909b2a1ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH4 = N3.frac (3297851252454010465569575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b95b8ca7cc16e5bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2966083498468862763601 : Int) * (3297851252454010465569575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9781702180308712098015820058416077593043039575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH4) = N3.frac (-9781702180308712098015820058416077593043039575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9781702180308712098015820058416077593043039575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8974569465722800821699189162023088640969781332639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH4)) = N3.frac (8974569465722800821699189162023088640969781332639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8974569465722800821699189162023088640969781332639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8974569465722800821699189162023088640969781332639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH4)) = q11EdgeS002G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 3 2 q11EdgeS002G026082P07AtanH4 q11EdgeS002G026082P07AtanH3 q11EdgeS002G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc8c8688ab56c6ba : q11EdgeS002G026082P07AtanH2 = N3.frac (18998544261312728230762089511593329119233580431737392182712658237359283317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanH2_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 2 4 = q11EdgeS002G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH2 = N3.frac (18998544261312728230762089511593329119233580431737392182712658237359283317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc8c8688ab56c6ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH3 = N3.frac (8974569465722800821699189162023088640969781332639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f746c83909b2a1ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2966083498468862763601 : Int) * (8974569465722800821699189162023088640969781332639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-26619322398142917601410747727717086992178727823783869639571782202473039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH3) = N3.frac (-26619322398142917601410747727717086992178727823783869639571782202473039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-26619322398142917601410747727717086992178727823783869639571782202473039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18998544261312728230762089511593329119233580431737392182712658237359283317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH3)) = N3.frac (18998544261312728230762089511593329119233580431737392182712658237359283317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18998544261312728230762089511593329119233580431737392182712658237359283317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18998544261312728230762089511593329119233580431737392182712658237359283317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH3)) = q11EdgeS002G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 2 3 q11EdgeS002G026082P07AtanH3 q11EdgeS002G026082P07AtanH2 q11EdgeS002G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_774c05dcb1500b2f : q11EdgeS002G026082P07AtanH1 = N3.frac (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanH1_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 1 5 = q11EdgeS002G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH1 = N3.frac (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_774c05dcb1500b2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH2 = N3.frac (18998544261312728230762089511593329119233580431737392182712658237359283317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc8c8688ab56c6ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2966083498468862763601 : Int) * (18998544261312728230762089511593329119233580431737392182712658237359283317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-56351268628409992989377174530728017738188581945711798186964724902220567821713693866361354144517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH2) = N3.frac (-56351268628409992989377174530728017738188581945711798186964724902220567821713693866361354144517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-56351268628409992989377174530728017738188581945711798186964724902220567821713693866361354144517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH2)) = N3.frac (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH2)) = q11EdgeS002G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 1 4 q11EdgeS002G026082P07AtanH2 q11EdgeS002G026082P07AtanH1 q11EdgeS002G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fae2d712ed5973c0 : q11EdgeS002G026082P07AtanH0 = N3.frac (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanH0_exact : hsum (-q11EdgeS002G026082P07AtanDown ^ 2) 0 6 = q11EdgeS002G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge8 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (-2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P07AtanH0 = N3.frac (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fae2d712ed5973c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P07AtanH1 = N3.frac (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_774c05dcb1500b2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2966083498468862763601 : Int) * (9580621491092883542816287163851430936816982212280592691222539404139434835602660662682549624026363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-28416923309806752530912108585997847635656935802019397625493321102337572437253329912643369437044649878135598065060813163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH1) = N3.frac (-28416923309806752530912108585997847635656935802019397625493321102337572437253329912643369437044649878135598065060813163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-28416923309806752530912108585997847635656935802019397625493321102337572437253329912643369437044649878135598065060813163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH1)) = N3.frac (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P07AtanDown ^ 2)) * q11EdgeS002G026082P07AtanH1)) = q11EdgeS002G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P07AtanDown ^ 2) 0 5 q11EdgeS002G026082P07AtanH1 q11EdgeS002G026082P07AtanH0 q11EdgeS002G026082P07AtanH1_exact hBridge33
theorem q11EdgeS002G026082P07AtanP0_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51088de24a7061ad : q11EdgeS002G026082P07AtanP1 = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP1_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP1 = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51088de24a7061ad
  have hBridge2 : q11EdgeS002G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP0 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2966083498468862763601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2966083498468862763601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP0 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 0 q11EdgeS002G026082P07AtanP0 q11EdgeS002G026082P07AtanP1 q11EdgeS002G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_978e6489c01cc14f : q11EdgeS002G026082P07AtanP2 = N3.frac (8797651319889288216107034603687567210487201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP2_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP2 = N3.frac (8797651319889288216107034603687567210487201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_978e6489c01cc14f
  have hBridge2 : q11EdgeS002G026082P07AtanP1 = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51088de24a7061ad
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2966083498468862763601 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8797651319889288216107034603687567210487201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP1 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (8797651319889288216107034603687567210487201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8797651319889288216107034603687567210487201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8797651319889288216107034603687567210487201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP1 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 1 q11EdgeS002G026082P07AtanP1 q11EdgeS002G026082P07AtanP2 q11EdgeS002G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ccf46402964b76c8 : q11EdgeS002G026082P07AtanP3 = N3.frac (26094568405206428075802210110073410616693869974182557530499170801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP3_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP3 = N3.frac (26094568405206428075802210110073410616693869974182557530499170801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccf46402964b76c8
  have hBridge2 : q11EdgeS002G026082P07AtanP2 = N3.frac (8797651319889288216107034603687567210487201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_978e6489c01cc14f
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8797651319889288216107034603687567210487201 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26094568405206428075802210110073410616693869974182557530499170801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP2 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (26094568405206428075802210110073410616693869974182557530499170801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26094568405206428075802210110073410616693869974182557530499170801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26094568405206428075802210110073410616693869974182557530499170801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP2 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 2 q11EdgeS002G026082P07AtanP2 q11EdgeS002G026082P07AtanP3 q11EdgeS002G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae209e086a992184 : q11EdgeS002G026082P07AtanP4 = N3.frac (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP4_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP4 = N3.frac (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae209e086a992184
  have hBridge2 : q11EdgeS002G026082P07AtanP3 = N3.frac (26094568405206428075802210110073410616693869974182557530499170801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccf46402964b76c8
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26094568405206428075802210110073410616693869974182557530499170801 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP3 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP3 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 3 q11EdgeS002G026082P07AtanP3 q11EdgeS002G026082P07AtanP4 q11EdgeS002G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a12b22db38d5b4d1 : q11EdgeS002G026082P07AtanP5 = N3.frac (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP5_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP5 = N3.frac (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a12b22db38d5b4d1
  have hBridge2 : q11EdgeS002G026082P07AtanP4 = N3.frac (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae209e086a992184
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77398668746349735056601253583927967746026372758911311512540210660169556964795784814401 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP4 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP4 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 4 q11EdgeS002G026082P07AtanP4 q11EdgeS002G026082P07AtanP5 q11EdgeS002G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a4f9aa9b5606912 : q11EdgeS002G026082P07AtanP6 = N3.frac (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanP6_exact : (q11EdgeS002G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P07AtanP6 = N3.frac (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a4f9aa9b5606912
  have hBridge2 : q11EdgeS002G026082P07AtanP5 = N3.frac (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a12b22db38d5b4d1
  have hBridge3 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54461761801 : Int) * (-54461761801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2966083498468862763601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P07AtanDown ^ 2) = (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanDown) := pow_two q11EdgeS002G026082P07AtanDown
  have hBridge10 : (q11EdgeS002G026082P07AtanDown ^ 2) = N3.frac (2966083498468862763601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229570914172005650615508957080914319065806552067321089540855879316401619333017563411715747989373761723418001 : Int) * (2966083498468862763601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P07AtanP5 * (q11EdgeS002G026082P07AtanDown ^ 2)) = N3.frac (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P07AtanP5 * (q11EdgeS002G026082P07AtanDown ^ 2)) = q11EdgeS002G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P07AtanDown ^ 2) 5 q11EdgeS002G026082P07AtanP5 q11EdgeS002G026082P07AtanP6 q11EdgeS002G026082P07AtanP5_exact hBridge19
def q11EdgeS002G026082P07AtanSeries : QI := ⟨((-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449 : Rat) / (45045 * 2 ^ 507)), ((-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G026082P07AtanShifted : QI := ⟨((263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G026082P07AtanPositive : QI := ⟨((2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G026082P07AtanValue : QI := ⟨((1566321221449 : Rat) / 1099511627776), ((1566321221451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c39d6666a0a5846 : q11EdgeS002G026082P07AtanSeries.lo = N3.frac (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69c9c26450aeb094 : q11EdgeS002G026082P07AtanSeries.hi = N3.frac (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanSeries_exact : atser q11EdgeS002G026082P07AtanRatio = q11EdgeS002G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P07AtanRatio q11EdgeS002G026082P07AtanDown q11EdgeS002G026082P07AtanUp q11EdgeS002G026082P07AtanH0 q11EdgeS002G026082P07AtanP6 q11EdgeS002G026082P07AtanSeries
    q11EdgeS002G026082P07AtanDown_exact q11EdgeS002G026082P07AtanUp_exact q11EdgeS002G026082P07AtanH0_exact q11EdgeS002G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07AtanDown = N3.frac (-54461761801) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P07AtanUp = N3.frac (-108923523601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P07AtanH0 = N3.frac (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fae2d712ed5973c0
  have hBridge7 : q11EdgeS002G026082P07AtanP6 = N3.frac (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a4f9aa9b5606912
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54461761801 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54461761800 rfl
  have hBridge11 : q11EdgeS002G026082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-54461761801 : Int) * (8709371970802632957584087824021849949778826044816398055458720224223193687609968095274584315246234242627142225065378702997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-474327741710158922919576727499742397784218236686205621675192408639944884874100887398054084666231101984209060318859786574480938817597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) = N3.frac (-474327741710158922919576727499742397784218236686205621675192408639944884874100887398054084666231101984209060318859786574480938817597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G026082P07AtanDown) = N3.frac (54461761801) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54461761801) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54461761801 : Int) * (680926500253997547114509206485465788821122375556246013338850286279414427619278159306968865105896501785364814025206534548570981601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) = N3.frac (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat)) = N3.frac (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-474327741710158922919576727499742397784218236686205621675192408639944884874100887398054084666231101984209060318859786574480938817597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) - (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat))) = N3.frac (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-474327741710158922919576727499742397784218236686205621675192408639944884874100887398054084666231101984209060318859786574480938817597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (37084456860821780408988675274632962159310535415015535256216332990550127086763882627737869570720635920793709729327462294412949864894415623401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1863637925216829018406342922396554505978125805648783275630070165464746689498364409833282316072510605718972728660932766846794294115412051880513595582198397519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) + (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat))) = N3.frac (-1863637925216829018406342922396554505978125805648783275630070165464746689498364409833282316072510605718972728660932766846794294115412051880513595582198397519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-108923523601 : Int) * 549755813888 - (-54461761801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G026082P07AtanUp - q11EdgeS002G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1863637925216829018406342922396554505978125805648783275630070165464746689498364409833282316072510605718972728660932766846794294115412051880513595582198397519 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) + (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P07AtanUp - q11EdgeS002G026082P07AtanDown)) = N3.frac (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G026082P07AtanSeries.lo = N3.frac (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c39d6666a0a5846
  have hBridge53 : q11EdgeS002G026082P07AtanSeries.hi = N3.frac (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c9c26450aeb094
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) - (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat))) = q11EdgeS002G026082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G026082P07AtanDown * q11EdgeS002G026082P07AtanH0) + (((-q11EdgeS002G026082P07AtanDown) * q11EdgeS002G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P07AtanUp - q11EdgeS002G026082P07AtanDown)) = q11EdgeS002G026082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_80aaf903b078e5ba : q11EdgeS002G026082P07AtanShifted.lo = N3.frac (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_431a9f8693cb6d86 : q11EdgeS002G026082P07AtanShifted.hi = N3.frac (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanShifted_exact : atanS q11EdgeS002G026082P07AtanReduced = q11EdgeS002G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P07AtanReduced q11EdgeS002G026082P07AtanRatio q11EdgeS002G026082P07AtanIndex q11EdgeS002G026082P07AtanSeries q11EdgeS002G026082P07AtanShifted
    q11EdgeS002G026082P07AtanIndex_exact q11EdgeS002G026082P07AtanRatio_exact q11EdgeS002G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G026082P07AtanSeries.lo = N3.frac (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c39d6666a0a5846
  have hBridge9 : q11EdgeS002G026082P07AtanSeries.hi = N3.frac (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c9c26450aeb094
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1863637925217086013692388417334788797497779012076547297640496223124072268685988922213993589779120829155097822667863867255218533429112333623077313882468566449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G026082P07AtanSeries.lo) = N3.frac (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1863637925199663593180636883570555476776949880814500365066551656493744403701693893478895555530723595414713085613948586657296764656387948601158915307342215759 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G026082P07AtanSeries.hi) = N3.frac (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G026082P07AtanShifted.lo = N3.frac (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80aaf903b078e5ba
  have hBridge21 : q11EdgeS002G026082P07AtanShifted.hi = N3.frac (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_431a9f8693cb6d86
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G026082P07AtanSeries.lo) = q11EdgeS002G026082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G026082P07AtanSeries.hi) = q11EdgeS002G026082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G026082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc379e494b9e5f23 : q11EdgeS002G026082P07AtanPositive.lo = N3.frac (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70c0abbfd8ee3241 : q11EdgeS002G026082P07AtanPositive.hi = N3.frac (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P07AtanPositive_exact : atanP q11EdgeS002G026082P07AtanMagnitude = q11EdgeS002G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P07AtanMagnitude q11EdgeS002G026082P07AtanReduced q11EdgeS002G026082P07AtanShifted q11EdgeS002G026082P07AtanPositive
    q11EdgeS002G026082P07AtanReduced_exact q11EdgeS002G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07AtanMagnitude = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117171627068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117171627068749999999 rfl
  have hInt7 : (1 : Int) * 117171627068750000000 < (795533389174818412163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678361762106068412162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P07AtanShifted.lo = N3.frac (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80aaf903b078e5ba
  have hBridge24 : q11EdgeS002G026082P07AtanShifted.hi = N3.frac (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_431a9f8693cb6d86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (263212929364045751102886079127040036911292353762636466671130688695199643083775049769996455650175505095490478801452638761508751732344193531313440981870491432287836666318049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P07AtanShifted.hi) = N3.frac (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (263212929362384219602117541317000532038233688628701651383567954213663313102398650461589057135970176491411016388716385890549435327193300650686513839409634134609621736502047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P07AtanShifted.lo) = N3.frac (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P07AtanPositive.lo = N3.frac (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc379e494b9e5f23
  have hBridge46 : q11EdgeS002G026082P07AtanPositive.hi = N3.frac (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70c0abbfd8ee3241
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P07AtanShifted.hi) = q11EdgeS002G026082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P07AtanShifted.lo) = q11EdgeS002G026082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P07AtanValue_exact : atanI q11EdgeS002G026082P07AtanArgument = q11EdgeS002G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P07AtanArgument q11EdgeS002G026082P07AtanMagnitude q11EdgeS002G026082P07AtanPositive q11EdgeS002G026082P07AtanValue
    q11EdgeS002G026082P07AtanMagnitude_exact q11EdgeS002G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07AtanArgument = N3.frac (795533389174818412163) (117171627068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117171627068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117171627068749999999 rfl
  have hInt7 : (0 : Int) * 117171627068750000000 ≤ (795533389174818412163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795533389174818412163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P07AtanPositive.lo = N3.frac (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc379e494b9e5f23
  have hBridge10 : q11EdgeS002G026082P07AtanPositive.hi = N3.frac (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70c0abbfd8ee3241
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1566321221449 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182499192506544504330293488962734031175907200762814087710754921323348969040966402709471164246773893583687185724525056912246308925440691117934145451766951962030907857043456 rfl
  have hInt13 : (2564103108045682878044204817829185360663101300281788161977280239853703818120412163683202512574908400115285500934613412802239931795455134521311531183487778116477412324422431 : Int) * 1099511627776 < ((1566321221449 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1617426099640449032470782315402490624727396521942384318567014361829609366640778779477014447433162053179761186913731088090319503099820631270825419065609048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P07AtanPositive.lo) = N3.frac (1566321221449) 1099511627776 := root129_rdn_cert (1566321221449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1566321221451 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 209447115265860109271822030002837612454852729864462217983245382592182610504409969315127604902763866733931615127974166301495606987130804895579593726210342237953751030693887 rfl
  have hInt17 : (2564103108047344409553972982099959833220165344437549100544359492948766140133177409407374702767522454630297391405749345407016490063797308126951287386074942026099425076825313 : Int) * 1099511627776 ≤ (1566321221451 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1590478176881133427529253774362387043448450992840736188294523900560775725177335212871358006777172080029516757510281978701070205038130517493179970791165657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G026082P07AtanPositive.hi) = N3.frac (1566321221451) 1099511627776 := root129_rup_cert (1566321221451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P07AtanValue.lo = N3.frac (1566321221449) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082P07AtanValue.hi = N3.frac (1566321221451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1566321221449 : Int) * 1099511627776 = (1566321221449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P07AtanPositive.lo) = q11EdgeS002G026082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1566321221451 : Int) * 1099511627776 = (1566321221451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P07AtanPositive.hi) = q11EdgeS002G026082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P07 : EV := ⟨⟨((-757476457843 : Rat) / 1099511627776), ((-47342278615 : Rat) / 68719476736)⟩, ⟨((134861762883 : Rat) / 549755813888), ((539447051535 : Rat) / 2199023255552)⟩, ⟨((1566321221449 : Rat) / 1099511627776), ((1566321221451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082P07AtU_exact : edge q11EdgeS002G026082P07U q11EdgeS002G026082Y = q11EdgeS002G026082P07 := by
  refine q11Edge082_exact q11EdgeS002G026082P07U q11EdgeS002G026082Y q11EdgeS002G026082P07LogArgument q11EdgeS002G026082P07AtanArgument q11EdgeS002G026082P07LogValue q11EdgeS002G026082P07AtanValue q11EdgeS002G026082P07
    q11EdgeS002G026082P07LogArgument_exact q11EdgeS002G026082P07AtanArgument_exact q11EdgeS002G026082P07LogValue_exact q11EdgeS002G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P07U = N3.frac (795533389174818412163) (629188841613222700625) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (629188841613222700625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629188841613222700624 rfl
  have hInt18 : (0 : Int) * 629188841613222700625 ≤ (795533389174818412163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795533389174818412163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P07LogValue.lo = N3.frac (134861762883) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G026082P07LogValue.hi = N3.frac (539447051535) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (134861762883 : Int) * (549755813888 : Int) = (134861762883 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) = N3.frac (134861762883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539447051535 : Int) * (2199023255552 : Int) = (539447051535 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) = N3.frac (539447051535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P07AtanValue.lo = N3.frac (1566321221449) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082P07AtanValue.hi = N3.frac (1566321221451) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((134861762883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414894051005 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-414894051005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69180044742065033736938848256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (795533389174818412163 : Int) * (-414894051005 : Int) * (69180044742065033736938848256000 : Int) = (-66012414108895525031513766874763 : Int) * 629188841613222700625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66012414108895525031513766874763) (69180044742065033736938848256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1566321221449 : Int) * (8647505592758129217117356032 : Int) = (2294105075368640143720234375 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.lo) = N3.frac (2294105075368640143720234375) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69180044742065033736938848256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69180044742065033736938848256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66012414108895525031513766874763 : Int) * 8647505592758129217117356032 + (2294105075368640143720234375 : Int) * 69180044742065033736938848256000) * (69180044742065033736938848256000 : Int) = (-47659573505946403881751891874763 : Int) * 69180044742065033736938848256000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.lo)) = N3.frac (-47659573505946403881751891874763) (69180044742065033736938848256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539447051535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659576204017 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1659576204017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (629188841613222700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (795533389174818412163 : Int) * (-1659576204017 : Int) * (1383600894841300674738776965120000 : Int) = (-1320248282175523900462750882258771 : Int) * 629188841613222700625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1320248282175523900462750882258771) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1566321221451 : Int) * (8647505592758129217117356032 : Int) = (2294105075371569434396953125 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.hi) = N3.frac (2294105075371569434396953125) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1320248282175523900462750882258771 : Int) * 8647505592758129217117356032 + (2294105075371569434396953125 : Int) * 1383600894841300674738776965120000) * (1383600894841300674738776965120000 : Int) = (-953191470116072790959238382258771 : Int) * 1383600894841300674738776965120000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.hi)) = N3.frac (-953191470116072790959238382258771) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69180044742065033736938848256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-757476457843 : Int) * 69180044742065033736938848256000 ≤ (-47659573505946403881751891874763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6624588764184585066743607590912 rfl
  have hInt80 : (-47659573505946403881751891874763 : Int) * 1099511627776 < ((-757476457843 : Int)+1) * 69180044742065033736938848256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62555455977880448670195240665087 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.lo))) = N3.frac (-757476457843) 1099511627776 := root129_rdn_cert (-757476457843 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1383600894841300674738776965120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-757476457840 : Int)-1) * 1383600894841300674738776965120000 < (-953191470116072790959238382258771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504710886276473365063385642696703 rfl
  have hInt84 : (-953191470116072790959238382258771 : Int) * 1099511627776 ≤ (-757476457840 : Int) * 1383600894841300674738776965120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 878890008564827309675391322423296 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.hi))) = N3.frac (-757476457840) 1099511627776 := root129_rup_cert (-757476457840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P07.g.lo = N3.frac (-757476457843) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-757476457843 : Int) * 1099511627776 = (-757476457843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.lo))) = q11EdgeS002G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P07.g.hi = N3.frac (-47342278615) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-757476457840 : Int) * 68719476736 = (-47342278615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P07AtanValue.hi))) = q11EdgeS002G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P07.l.lo = N3.frac (134861762883) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134861762883 : Int) * 549755813888 = (134861762883 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.lo) = q11EdgeS002G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P07.l.hi = N3.frac (539447051535) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539447051535 : Int) * 2199023255552 = (539447051535 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P07LogValue.hi) = q11EdgeS002G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P07.a.lo = N3.frac (1566321221449) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1566321221449 : Int) * 1099511627776 = (1566321221449 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082P07AtanValue.lo = q11EdgeS002G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P07.a.hi = N3.frac (1566321221451) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1566321221451 : Int) * 1099511627776 = (1566321221451 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082P07AtanValue.hi = q11EdgeS002G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P07_exact : edge (q11EdgeS002G026082X - pinnedEdge 7) q11EdgeS002G026082Y = q11EdgeS002G026082P07 := by
  rw [q11EdgeS002G026082P07U_exact]
  exact q11EdgeS002G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
