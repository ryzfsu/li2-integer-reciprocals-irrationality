/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082F02U : Rat := ((24564490890152211191581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082F02LogArgument : Rat := ((603776765839547776749240706641022507885279561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082F02AtanArgument : Rat := ((24564490890152211191581 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082F02U_exact : q11EdgeS001G028082X + frequencyEdge 2 = q11EdgeS001G028082F02U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 2 + (5 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (24564490890152211191581 : Int) * 5013827087476470845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G028082X + frequencyEdge 2) = N3.frac (24564490890152211191581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082F02U = N3.frac (24564490890152211191581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24564490890152211191581 : Int) * 5013827087476470845000 = (24564490890152211191581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X + frequencyEdge 2) = q11EdgeS001G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082F02LogArgument_exact : q11EdgeS001G028082F02U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082F02LogArgument := by
  have hBridge1 : q11EdgeS001G028082F02U = N3.frac (24564490890152211191581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24564490890152211191581 : Int) * (24564490890152211191581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (603414212692370972957918206641022507885279561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082F02U * q11EdgeS001G028082F02U) = N3.frac (603414212692370972957918206641022507885279561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02U ^ 2) = (q11EdgeS001G028082F02U * q11EdgeS001G028082F02U) := pow_two q11EdgeS001G028082F02U
  have hBridge8 : (q11EdgeS001G028082F02U ^ 2) = N3.frac (603414212692370972957918206641022507885279561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((603414212692370972957918206641022507885279561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082F02U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082F02LogArgument = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 = (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082F02U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082F02AtanArgument_exact : q11EdgeS001G028082F02U / q11EdgeS001G028082Y = q11EdgeS001G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G028082F02U = N3.frac (24564490890152211191581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24564490890152211191581 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (24564490890152211191581 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082F02U / q11EdgeS001G028082Y) = N3.frac (24564490890152211191581) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082F02AtanArgument = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24564490890152211191581 : Int) * 602123863650000000000 = (24564490890152211191581 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082F02U / q11EdgeS001G028082Y) = q11EdgeS001G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082F02LogK : Int := 5
def q11EdgeS001G028082F02LogDown : Rat := ((825253814447 : Rat) / 1099511627776)
def q11EdgeS001G028082F02LogUp : Rat := ((51578363403 : Rat) / 68719476736)
def q11EdgeS001G028082F02LogY : Rat := ((-274257813329 : Rat) / 1924765442223)
theorem q11EdgeS001G028082F02LogK_exact : logRed q11EdgeS001G028082F02LogArgument = q11EdgeS001G028082F02LogK := by
  have hBridge1 : q11EdgeS001G028082F02LogArgument = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12372998236667599809808122977163536125941959 : Int) * 603776765839547776749240706641022507885279561 + (297175254409678340830245473033803735473390927 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082F02LogArgument.num = (603776765839547776749240706641022507885279561 : Int) ∧ q11EdgeS001G028082F02LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (-12372998236667599809808122977163536125941959) (297175254409678340830245473033803735473390927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 603776765839547776749240706641022507885279561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (603776765839547776749240706641022507885279561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 603776765839547776749240706641022507885279561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402215393009804646830089303938160224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603776765839547776749240706641022507885279561 : Int) * 1 * (402215393009804646830089303938160224400000000 : Int) = (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082F02LogArgument / pow2z (4 : Int)) = N3.frac (603776765839547776749240706641022507885279561) (402215393009804646830089303938160224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402215393009804646830089303938160224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402215393009804646830089303938160224399999999 rfl
  have hInt41 : (4 : Int) * 402215393009804646830089303938160224400000000 < (603776765839547776749240706641022507885279561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202468725479424742927364904170426626055838682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 603776765839547776749240706641022507885279561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G028082F02LogDown_exact : rdn (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK) = q11EdgeS001G028082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogArgument = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603776765839547776749240706641022507885279561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK) = N3.frac (603776765839547776749240706641022507885279561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804430786019609293660178607876320448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825253814447 : Int) * 804430786019609293660178607876320448800000000 ≤ (603776765839547776749240706641022507885279561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288957515605724793667422562890561770332686336 rfl
  have hInt18 : (603776765839547776749240706641022507885279561 : Int) * 1099511627776 < ((825253814447 : Int)+1) * 804430786019609293660178607876320448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515473270413884499992756044985758678467313663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK)) = N3.frac (825253814447) 1099511627776 := root129_rdn_cert (825253814447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F02LogDown = N3.frac (825253814447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825253814447 : Int) * 1099511627776 = (825253814447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK)) = q11EdgeS001G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F02LogUp_exact : rup (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK) = q11EdgeS001G028082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogArgument = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603776765839547776749240706641022507885279561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (603776765839547776749240706641022507885279561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK) = N3.frac (603776765839547776749240706641022507885279561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804430786019609293660178607876320448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825253814448 : Int)-1) * 804430786019609293660178607876320448800000000 < (603776765839547776749240706641022507885279561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288957515605724793667422562890561770332686335 rfl
  have hInt18 : (603776765839547776749240706641022507885279561 : Int) * 1099511627776 ≤ (825253814448 : Int) * 804430786019609293660178607876320448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515473270413884499992756044985758678467313664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK)) = N3.frac (825253814448) 1099511627776 := root129_rup_cert (825253814448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F02LogUp = N3.frac (51578363403) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825253814448 : Int) * 68719476736 = (51578363403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082F02LogArgument / pow2z q11EdgeS001G028082F02LogK)) = q11EdgeS001G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F02LogY_exact : logCoordinate q11EdgeS001G028082F02LogDown = q11EdgeS001G028082F02LogY := by
  have hBridge1 : q11EdgeS001G028082F02LogDown = N3.frac (825253814447) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825253814447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274257813329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082F02LogDown - (1 : Rat)) = N3.frac (-274257813329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825253814447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924765442223 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082F02LogDown + (1 : Rat)) = N3.frac (1924765442223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274257813329 : Int) * 1099511627776 * (1924765442223 : Int) = (-274257813329 : Int) * 1099511627776 * (1924765442223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082F02LogDown - (1 : Rat)) / (q11EdgeS001G028082F02LogDown + (1 : Rat))) = N3.frac (-274257813329) (1924765442223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082F02LogDown = ((q11EdgeS001G028082F02LogDown - (1 : Rat)) / (q11EdgeS001G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082F02LogDown = N3.frac (-274257813329) (1924765442223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt23 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274257813329 : Int) * 1924765442223 = (-274257813329 : Int) * 1924765442223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082F02LogDown = q11EdgeS001G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082F02LogH0 : Rat := ((10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764 : Rat) / 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995)
def q11EdgeS001G028082F02LogH1 : Rat := ((906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609 : Rat) / 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155)
def q11EdgeS001G028082F02LogH2 : Rat := ((147145332004418474967348533332328803929665368704711785416387156348796120864 : Rat) / 725043128739803033520189923405520576859940420776135526447840863329753894195)
def q11EdgeS001G028082F02LogH3 : Rat := ((5681418737527723499548855429930055750284296549205 : Rat) / 39141567289375013205857721559750192655060323113591)
def q11EdgeS001G028082F02LogH4 : Rat := ((511467879220777157451348 : Rat) / 4527993564814989806999891)
def q11EdgeS001G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F02LogP1 : Rat := ((75217348172004610062241 : Rat) / 3704722007575900751181729)
def q11EdgeS001G028082F02LogP2 : Rat := ((5657649466028565254897351796399577865893942081 : Rat) / 13724965153417212422833227040431885736189983429441)
def q11EdgeS001G028082F02LogP3 : Rat := ((425553389721426560991412190291465711194616840745847122956098259063521 : Rat) / 50847180457077095857260072550517027468099717820664049906731696908839883489)
def q11EdgeS001G028082F02LogP4 : Rat := ((32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561 : Rat) / 188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481)
def q11EdgeS001G028082F02LogP5 : Rat := ((2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201 : Rat) / 697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649)
def q11EdgeS001G028082F02LogP6 : Rat := ((181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441 : Rat) / 2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121)
theorem q11EdgeS001G028082F02LogH6_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 6 0 = q11EdgeS001G028082F02LogH6 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082F02LogH5_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 5 1 = q11EdgeS001G028082F02LogH5 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3704722007575900751181729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH6)) = q11EdgeS001G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 5 0 q11EdgeS001G028082F02LogH6 q11EdgeS001G028082F02LogH5 q11EdgeS001G028082F02LogH6_exact hBridge32
theorem q11EdgeS001G028082F02LogH4_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 4 2 = q11EdgeS001G028082F02LogH4 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH4 = N3.frac (511467879220777157451348) (4527993564814989806999891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751942083334908262999019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (1 : Int) * (40751942083334908262999019 : Int) = (75217348172004610062241 : Int) * 3704722007575900751181729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH5) = N3.frac (75217348172004610062241) (40751942083334908262999019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40751942083334908262999019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4527993564814989806999891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40751942083334908262999019 + (75217348172004610062241 : Int) * 9) * (4527993564814989806999891 : Int) = (511467879220777157451348 : Int) * 9 * 40751942083334908262999019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH5)) = N3.frac (511467879220777157451348) (4527993564814989806999891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4527993564814989806999891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4527993564814989806999891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (511467879220777157451348 : Int) * 4527993564814989806999891 = (511467879220777157451348 : Int) * 4527993564814989806999891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH5)) = q11EdgeS001G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 4 1 q11EdgeS001G028082F02LogH5 q11EdgeS001G028082F02LogH4 q11EdgeS001G028082F02LogH5_exact hBridge32
theorem q11EdgeS001G028082F02LogH3_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 3 3 = q11EdgeS001G028082F02LogH3 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH3 = N3.frac (5681418737527723499548855429930055750284296549205) (39141567289375013205857721559750192655060323113591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH4 = N3.frac (511467879220777157451348) (4527993564814989806999891) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4527993564814989806999891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5591652469910716172265388794250027522151474730513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (511467879220777157451348 : Int) * (5591652469910716172265388794250027522151474730513 : Int) = (12823752516715332469066662240004032590403116956 : Int) * 3704722007575900751181729 * 4527993564814989806999891 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH4) = N3.frac (12823752516715332469066662240004032590403116956) (5591652469910716172265388794250027522151474730513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5591652469910716172265388794250027522151474730513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39141567289375013205857721559750192655060323113591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5591652469910716172265388794250027522151474730513 + (12823752516715332469066662240004032590403116956 : Int) * 7) * (39141567289375013205857721559750192655060323113591 : Int) = (5681418737527723499548855429930055750284296549205 : Int) * 7 * 5591652469910716172265388794250027522151474730513 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH4)) = N3.frac (5681418737527723499548855429930055750284296549205) (39141567289375013205857721559750192655060323113591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39141567289375013205857721559750192655060323113591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39141567289375013205857721559750192655060323113591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5681418737527723499548855429930055750284296549205 : Int) * 39141567289375013205857721559750192655060323113591 = (5681418737527723499548855429930055750284296549205 : Int) * 39141567289375013205857721559750192655060323113591 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH4)) = q11EdgeS001G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 3 2 q11EdgeS001G028082F02LogH4 q11EdgeS001G028082F02LogH3 q11EdgeS001G028082F02LogH4_exact hBridge32
theorem q11EdgeS001G028082F02LogH2_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 2 4 = q11EdgeS001G028082F02LogH2 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH2 = N3.frac (147145332004418474967348533332328803929665368704711785416387156348796120864) (725043128739803033520189923405520576859940420776135526447840863329753894195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH3 = N3.frac (5681418737527723499548855429930055750284296549205) (39141567289375013205857721559750192655060323113591) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39141567289375013205857721559750192655060323113591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145008625747960606704037984681104115371988084155227105289568172665950778839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (5681418737527723499548855429930055750284296549205 : Int) * (145008625747960606704037984681104115371988084155227105289568172665950778839 : Int) = (427341251291573652662109730244937711535456909896936025363796736569068405 : Int) * 3704722007575900751181729 * 39141567289375013205857721559750192655060323113591 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH3) = N3.frac (427341251291573652662109730244937711535456909896936025363796736569068405) (145008625747960606704037984681104115371988084155227105289568172665950778839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145008625747960606704037984681104115371988084155227105289568172665950778839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (725043128739803033520189923405520576859940420776135526447840863329753894195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145008625747960606704037984681104115371988084155227105289568172665950778839 + (427341251291573652662109730244937711535456909896936025363796736569068405 : Int) * 5) * (725043128739803033520189923405520576859940420776135526447840863329753894195 : Int) = (147145332004418474967348533332328803929665368704711785416387156348796120864 : Int) * 5 * 145008625747960606704037984681104115371988084155227105289568172665950778839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH3)) = N3.frac (147145332004418474967348533332328803929665368704711785416387156348796120864) (725043128739803033520189923405520576859940420776135526447840863329753894195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (725043128739803033520189923405520576859940420776135526447840863329753894195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (725043128739803033520189923405520576859940420776135526447840863329753894195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147145332004418474967348533332328803929665368704711785416387156348796120864 : Int) * 725043128739803033520189923405520576859940420776135526447840863329753894195 = (147145332004418474967348533332328803929665368704711785416387156348796120864 : Int) * 725043128739803033520189923405520576859940420776135526447840863329753894195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH3)) = q11EdgeS001G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 2 3 q11EdgeS001G028082F02LogH3 q11EdgeS001G028082F02LogH2 q11EdgeS001G028082F02LogH3_exact hBridge32
theorem q11EdgeS001G028082F02LogH1_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 1 5 = q11EdgeS001G028082F02LogH1 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH1 = N3.frac (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609) (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH2 = N3.frac (147145332004418474967348533332328803929665368704711785416387156348796120864) (725043128739803033520189923405520576859940420776135526447840863329753894195) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (725043128739803033520189923405520576859940420776135526447840863329753894195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (147145332004418474967348533332328803929665368704711785416387156348796120864 : Int) * (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) = (11067881669261557423147333941787932805943363936236651863312175668317133876962602409030602398696224 : Int) * 3704722007575900751181729 * 725043128739803033520189923405520576859940420776135526447840863329753894195 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH2) = N3.frac (11067881669261557423147333941787932805943363936236651863312175668317133876962602409030602398696224) (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 + (11067881669261557423147333941787932805943363936236651863312175668317133876962602409030602398696224 : Int) * 3) * (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) = (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609 : Int) * 3 * 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH2)) = N3.frac (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609) (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609 : Int) * 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 = (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609 : Int) * 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH2)) = q11EdgeS001G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 1 4 q11EdgeS001G028082F02LogH2 q11EdgeS001G028082F02LogH1 q11EdgeS001G028082F02LogH2_exact hBridge32
theorem q11EdgeS001G028082F02LogH0_exact : hsum (q11EdgeS001G028082F02LogY ^ 2) 0 6 = q11EdgeS001G028082F02LogH0 := by
  have hBridge1 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt2 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge6 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge8 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F02LogH0 = N3.frac (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764) (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F02LogH1 = N3.frac (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609) (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155) := rfl
  have hInt19 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75217348172004610062241 : Int) * (906428960163940009959150634408183826944216232572351339962731892100962733318329052385406564359750609 : Int) * (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) = (68179182689839172622341981438684747921734623550690660328354663303659398433044522376992571664619303094023825170622727654769 : Int) * 3704722007575900751181729 * 2686083235484035357608009901399187682414818605908344064298259149297936798324099349929127885883163155 := rfl
  have hBridge23 : ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH1) = N3.frac (68179182689839172622341981438684747921734623550690660328354663303659398433044522376992571664619303094023825170622727654769) (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 + (68179182689839172622341981438684747921734623550690660328354663303659398433044522376992571664619303094023825170622727654769 : Int) * 1) * (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) = (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764 : Int) * 1 * 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH1)) = N3.frac (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764) (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764 : Int) * 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 = (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764 : Int) * 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F02LogY ^ 2) * q11EdgeS001G028082F02LogH1)) = q11EdgeS001G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 0 5 q11EdgeS001G028082F02LogH1 q11EdgeS001G028082F02LogH0 q11EdgeS001G028082F02LogH1_exact hBridge32
theorem q11EdgeS001G028082F02LogP0_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F02LogP0 := by
  have hBridge1 : q11EdgeS001G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082F02LogP1_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F02LogP1 := by
  have hBridge1 : q11EdgeS001G028082F02LogP1 = N3.frac (75217348172004610062241) (3704722007575900751181729) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75217348172004610062241 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP0 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75217348172004610062241 : Int) * 3704722007575900751181729 = (75217348172004610062241 : Int) * 3704722007575900751181729 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP0 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 0 q11EdgeS001G028082F02LogP0 q11EdgeS001G028082F02LogP1 q11EdgeS001G028082F02LogP0_exact hBridge19
theorem q11EdgeS001G028082F02LogP2_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F02LogP2 := by
  have hBridge1 : q11EdgeS001G028082F02LogP2 = N3.frac (5657649466028565254897351796399577865893942081) (13724965153417212422833227040431885736189983429441) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP1 = N3.frac (75217348172004610062241) (3704722007575900751181729) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13724965153417212422833227040431885736189983429441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75217348172004610062241 : Int) * (75217348172004610062241 : Int) * (13724965153417212422833227040431885736189983429441 : Int) = (5657649466028565254897351796399577865893942081 : Int) * 3704722007575900751181729 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP1 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (5657649466028565254897351796399577865893942081) (13724965153417212422833227040431885736189983429441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13724965153417212422833227040431885736189983429441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13724965153417212422833227040431885736189983429441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5657649466028565254897351796399577865893942081 : Int) * 13724965153417212422833227040431885736189983429441 = (5657649466028565254897351796399577865893942081 : Int) * 13724965153417212422833227040431885736189983429441 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP1 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 1 q11EdgeS001G028082F02LogP1 q11EdgeS001G028082F02LogP2 q11EdgeS001G028082F02LogP1_exact hBridge19
theorem q11EdgeS001G028082F02LogP3_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F02LogP3 := by
  have hBridge1 : q11EdgeS001G028082F02LogP3 = N3.frac (425553389721426560991412190291465711194616840745847122956098259063521) (50847180457077095857260072550517027468099717820664049906731696908839883489) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP2 = N3.frac (5657649466028565254897351796399577865893942081) (13724965153417212422833227040431885736189983429441) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (13724965153417212422833227040431885736189983429441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50847180457077095857260072550517027468099717820664049906731696908839883489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5657649466028565254897351796399577865893942081 : Int) * (75217348172004610062241 : Int) * (50847180457077095857260072550517027468099717820664049906731696908839883489 : Int) = (425553389721426560991412190291465711194616840745847122956098259063521 : Int) * 13724965153417212422833227040431885736189983429441 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP2 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (425553389721426560991412190291465711194616840745847122956098259063521) (50847180457077095857260072550517027468099717820664049906731696908839883489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50847180457077095857260072550517027468099717820664049906731696908839883489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50847180457077095857260072550517027468099717820664049906731696908839883489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425553389721426560991412190291465711194616840745847122956098259063521 : Int) * 50847180457077095857260072550517027468099717820664049906731696908839883489 = (425553389721426560991412190291465711194616840745847122956098259063521 : Int) * 50847180457077095857260072550517027468099717820664049906731696908839883489 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP2 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 2 q11EdgeS001G028082F02LogP2 q11EdgeS001G028082F02LogP3 q11EdgeS001G028082F02LogP2_exact hBridge19
theorem q11EdgeS001G028082F02LogP4_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F02LogP4 := by
  have hBridge1 : q11EdgeS001G028082F02LogP4 = N3.frac (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561) (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP3 = N3.frac (425553389721426560991412190291465711194616840745847122956098259063521) (50847180457077095857260072550517027468099717820664049906731696908839883489) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (50847180457077095857260072550517027468099717820664049906731696908839883489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425553389721426560991412190291465711194616840745847122956098259063521 : Int) * (75217348172004610062241 : Int) * (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 : Int) = (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561 : Int) * 50847180457077095857260072550517027468099717820664049906731696908839883489 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP3 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561) (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561 : Int) * 188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 = (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561 : Int) * 188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP3 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 3 q11EdgeS001G028082F02LogP3 q11EdgeS001G028082F02LogP4 q11EdgeS001G028082F02LogP3_exact hBridge19
theorem q11EdgeS001G028082F02LogP5_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F02LogP5 := by
  have hBridge1 : q11EdgeS001G028082F02LogP5 = N3.frac (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201) (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP4 = N3.frac (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561) (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32008997480453309554233128525215775551988822755374783724573321762723012114118406574182610561 : Int) * (75217348172004610062241 : Int) * (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 : Int) = (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201 : Int) * 188374668462516765338743551526696279026493772362403349963774018262452710531819954410614163425572481 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP4 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201) (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201 : Int) * 697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 = (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201 : Int) * 697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP4 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 4 q11EdgeS001G028082F02LogP4 q11EdgeS001G028082F02LogP5 q11EdgeS001G028082F02LogP4_exact hBridge19
theorem q11EdgeS001G028082F02LogP6_exact : (q11EdgeS001G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F02LogP6 := by
  have hBridge1 : q11EdgeS001G028082F02LogP6 = N3.frac (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441) (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121) := rfl
  have hBridge2 : q11EdgeS001G028082F02LogP5 = N3.frac (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201) (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649) := rfl
  have hBridge3 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hInt4 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge8 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge10 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge9.trans hBridge8
  have hInt11 : (697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2407631908124074912601104246675919325808474165506671246364669090039573769798712257043636247723771969910386073927201 : Int) * (75217348172004610062241 : Int) * (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 : Int) = (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441 : Int) * 697875779922899828228070605703988042883340125035102370512853078398428936801234978528816995402708444517399792717999092399649 * 3704722007575900751181729 := rfl
  have hBridge15 : (q11EdgeS001G028082F02LogP5 * (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441) (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441 : Int) * 2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 = (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441 : Int) * 2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 := rfl
  have hBridge19 : (q11EdgeS001G028082F02LogP5 * (q11EdgeS001G028082F02LogY ^ 2)) = q11EdgeS001G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02LogY ^ 2) 5 q11EdgeS001G028082F02LogP5 q11EdgeS001G028082F02LogP6 q11EdgeS001G028082F02LogP5_exact hBridge19
def q11EdgeS001G028082F02LogPositive : QI := ⟨((3495133620929 : Rat) / 1099511627776), ((218445851311 : Rat) / 68719476736)⟩
theorem q11EdgeS001G028082F02LogPositive_exact : logPos q11EdgeS001G028082F02LogArgument q11EdgeS001G028082F02LogK = q11EdgeS001G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082F02LogArgument q11EdgeS001G028082F02LogK q11EdgeS001G028082F02LogDown q11EdgeS001G028082F02LogUp q11EdgeS001G028082F02LogY q11EdgeS001G028082F02LogH0 q11EdgeS001G028082F02LogP6 q11EdgeS001G028082F02LogPositive
    q11EdgeS001G028082F02LogDown_exact q11EdgeS001G028082F02LogUp_exact q11EdgeS001G028082F02LogY_exact q11EdgeS001G028082F02LogH0_exact q11EdgeS001G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02LogDown = N3.frac (825253814447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F02LogUp = N3.frac (51578363403) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G028082F02LogY = N3.frac (-274257813329) (1924765442223) := rfl
  have hBridge7 : q11EdgeS001G028082F02LogH0 = N3.frac (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764) (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995) := rfl
  have hBridge8 : q11EdgeS001G028082F02LogP6 = N3.frac (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441) (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825253814447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825253814446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924765442223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924765442222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274257813329 : Int) * 1 < (0 : Int) * 1924765442223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274257813328 rfl
  have hBridge16 : q11EdgeS001G028082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082F02LogY) = N3.frac (274257813329) (1924765442223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274257813329) (1924765442223))
  have hInt18 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274257813329 : Int) * (10019370859368225612170756173884440174221214184236409647270889299725701645413617364361975654258795271212502350964313489649764 : Int) * (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) = (-2747890742822633130816683997209973058119229997692036251446394291859995012771396020109819696171351317348626397261744332185001548700904356 : Int) * 1924765442223 * 9951191676678386439548414192445755426299479560685718986942534636422042246980572841984983082594175968118478525793690761994995 := rfl
  have hBridge22 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0) = N3.frac (-2747890742822633130816683997209973058119229997692036251446394291859995012771396020109819696171351317348626397261744332185001548700904356) (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2747890742822633130816683997209973058119229997692036251446394291859995012771396020109819696171351317348626397261744332185001548700904356 : Int) * (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) = (-5495781485645266261633367994419946116238459995384072502892788583719990025542792040219639392342702634697252794523488664370003097401808712 : Int) * 1 * 19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) = N3.frac (-5495781485645266261633367994419946116238459995384072502892788583719990025542792040219639392342702634697252794523488664370003097401808712) (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4976357404771989829217882460863467791726318605886904785506477973842023777950675757892973212437320477315067362723173014090176979076904726982364973527447107807983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274257813329 : Int) * (181095687503396357409477597852788035303302012100430315750100730514819503670916769463527030111505219495638787244878987057419716023912917441 : Int) * (4976357404771989829217882460863467791726318605886904785506477973842023777950675757892973212437320477315067362723173014090176979076904726982364973527447107807983 : Int) = (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 1924765442223 * 2585435760434562942782185988885309754124780535579191225978130550023092458086394788742111660662198016015396230888760758726248644836668508299094813121 := rfl
  have hBridge32 : ((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) = N3.frac (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089) (4976357404771989829217882460863467791726318605886904785506477973842023777950675757892973212437320477315067362723173014090176979076904726982364973527447107807983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924765442223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274257813329 : Int) * (-274257813329 : Int) * (3704722007575900751181729 : Int) = (75217348172004610062241 : Int) * 1924765442223 * 1924765442223 := rfl
  have hBridge37 : (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) = N3.frac (75217348172004610062241) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082F02LogY ^ 2) = (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogY) := pow_two q11EdgeS001G028082F02LogY
  have hBridge39 : (q11EdgeS001G028082F02LogY ^ 2) = N3.frac (75217348172004610062241) (3704722007575900751181729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3704722007575900751181729 - (75217348172004610062241 : Int) * 1) * (3704722007575900751181729 : Int) = (3629504659403896141119488 : Int) * 1 * 3704722007575900751181729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2)) = N3.frac (3629504659403896141119488) (3704722007575900751181729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4976357404771989829217882460863467791726318605886904785506477973842023777950675757892973212437320477315067362723173014090176979076904726982364973527447107807983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3704722007575900751181729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4875321913639960710322661868643386706185866530368809045024672964326557585776583750869886626338840039858039298800509933345085370900674533096685945537314764619776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3629504659403896141119488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 3704722007575900751181729 * (4875321913639960710322661868643386706185866530368809045024672964326557585776583750869886626338840039858039298800509933345085370900674533096685945537314764619776 : Int) = (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 4976357404771989829217882460863467791726318605886904785506477973842023777950675757892973212437320477315067362723173014090176979076904726982364973527447107807983 * (3629504659403896141119488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))) = N3.frac (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089) (4875321913639960710322661868643386706185866530368809045024672964326557585776583750869886626338840039858039298800509933345085370900674533096685945537314764619776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4875321913639960710322661868643386706185866530368809045024672964326557585776583750869886626338840039858039298800509933345085370900674533096685945537314764619776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * (2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 : Int) = (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 1 * 4875321913639960710322661868643386706185866530368809045024672964326557585776583750869886626338840039858039298800509933345085370900674533096685945537314764619776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2)))) = N3.frac (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089) (2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G028082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G028082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51578363403 : Int) * 1099511627776 - (825253814447 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825253814447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825253814447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825253814447 : Int) = (1 : Int) * 1099511627776 * (825253814447 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) / q11EdgeS001G028082F02LogDown) = N3.frac (1) (825253814447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5495781485645266261633367994419946116238459995384072502892788583719990025542792040219639392342702634697252794523488664370003097401808712 : Int) * 2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 - (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885) * (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) = (-269284020893526425401482729037619345022803016464735207582634152726096483759366188111936841947007868233971361791913360153899012969611731815879384464039867156491921 : Int) * 19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 * 2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) = N3.frac (-269284020893526425401482729037619345022803016464735207582634152726096483759366188111936841947007868233971361791913360153899012969611731815879384464039867156491921) (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-269284020893526425401482729037619345022803016464735207582634152726096483759366188111936841947007868233971361791913360153899012969611731815879384464039867156491921 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) * (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Int) = (56902070644656513519161074659254676527061502640152652258924512803658517631477079166602268129572981299553670729502078303789324044048596124595631507744446719789441978360121427571 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogK : Rat) * L2.lo)) = N3.frac (56902070644656513519161074659254676527061502640152652258924512803658517631477079166602268129572981299553670729502078303789324044048596124595631507744446719789441978360121427571) (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5495781485645266261633367994419946116238459995384072502892788583719990025542792040219639392342702634697252794523488664370003097401808712 : Int) * 2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 + (49666907257993396243907073047317272208417665131949916737563654762479901505906721605823723698266960543644074041817967443588423481690499011685566371089 : Int) * 19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885) * (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) = (-269284020855282906812827813929810898776368716864253605431032716838172469592256663952388666310523600986305802173307423141699178038048645734977700225041981050753391 : Int) * 19153709848207711311063489899541223869040619661057997671023155242161366667974350872693089864094552841319842468957222311574606392887673885 * 2437660956819980355161330934321693353092933265184404522512336482163278792888291875434943313169420019929019649400254966672542685450337266548342972768657382309888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) = N3.frac (-269284020855282906812827813929810898776368716864253605431032716838172469592256663952388666310523600986305802173307423141699178038048645734977700225041981050753391) (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825253814447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-269284020855282906812827813929810898776368716864253605431032716838172469592256663952388666310523600986305802173307423141699178038048645734977700225041981050753391 : Int) * 825253814447 + (1 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) * (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) = (-269284020854145681571397602552662621914083809952572945306783063063621535728401058798992141846264406735497569159116964147133461324380657085259337431511160875946351 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 * 825253814447 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) / q11EdgeS001G028082F02LogDown)) = N3.frac (-269284020854145681571397602552662621914083809952572945306783063063621535728401058798992141846264406735497569159116964147133461324380657085259337431511160875946351) (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-269284020854145681571397602552662621914083809952572945306783063063621535728401058798992141846264406735497569159116964147133461324380657085259337431511160875946351 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880) * (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Int) = (56902070645407641598285098551215491676223886073699319777169351255005009001426446251889534131790339380583296784468957758309147394388992348454745042710354875586468235352073664909 : Int) * 938499468375692436737112409713851940940779307095995741167249545632862335261992372042453175570226707672672565019098162168928933898379847621112044515933092189306880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) / q11EdgeS001G028082F02LogDown)) + ((q11EdgeS001G028082F02LogK : Rat) * L2.hi)) = N3.frac (56902070645407641598285098551215491676223886073699319777169351255005009001426446251889534131790339380583296784468957758309147394388992348454745042710354875586468235352073664909) (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495133620929 : Int) * 17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 ≤ (56902070644656513519161074659254676527061502640152652258924512803658517631477079166602268129572981299553670729502078303789324044048596124595631507744446719789441978360121427571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4747369712100629265486576386797353153378012359486062487431910791322586288795424031938881444571958123239221036005022143582686824737629607147266748803723455042877953607095812096 rfl
  have hInt115 : (56902070644656513519161074659254676527061502640152652258924512803658517631477079166602268129572981299553670729502078303789324044048596124595631507744446719789441978360121427571 : Int) * 1099511627776 < ((3495133620929 : Int)+1) * 17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13153087066915721227698703644671075285586436704692323078654849646315931763534447566160887681752251236362230170566521782063693292647850274542034637379692762557122046392904187903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogK : Rat) * L2.lo))) = N3.frac (3495133620929) 1099511627776 := root129_rdn_cert (3495133620929 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495133620976 : Int)-1) * 17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 < (56902070645407641598285098551215491676223886073699319777169351255005009001426446251889534131790339380583296784468957758309147394388992348454745042710354875586468235352073664909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7200414823264140215914320002622096927765683252928830597576635819315570526779793182060910668810177358787344339975933956592177209143166372198572030869127930876783761156560912383 rfl
  have hInt119 : (56902070645407641598285098551215491676223886073699319777169351255005009001426446251889534131790339380583296784468957758309147394388992348454745042710354875586468235352073664909 : Int) * 1099511627776 ≤ (3495133620976 : Int) * 17900456779016350493185280031468428438964449064178385566086760437638518052329871598099769126324209359601451206571543925646380117385479881689301386183416217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10700041955752210277270960028846331511198765811249554968510124618322947525550078416038858457514032000814106866595609969054202908242313509490729355314288286723216238843439087616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) / q11EdgeS001G028082F02LogDown)) + ((q11EdgeS001G028082F02LogK : Rat) * L2.hi))) = N3.frac (3495133620976) 1099511627776 := root129_rup_cert (3495133620976 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082F02LogPositive.lo = N3.frac (3495133620929) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082F02LogPositive.hi = N3.frac (218445851311) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495133620929 : Int) * 1099511627776 = (3495133620929 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogK : Rat) * L2.lo))) = q11EdgeS001G028082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495133620976 : Int) * 68719476736 = (218445851311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082F02LogY * q11EdgeS001G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F02LogY) * q11EdgeS001G028082F02LogP6) / ((1 : Rat) - (q11EdgeS001G028082F02LogY ^ 2))))) + ((q11EdgeS001G028082F02LogUp - q11EdgeS001G028082F02LogDown) / q11EdgeS001G028082F02LogDown)) + ((q11EdgeS001G028082F02LogK : Rat) * L2.hi))) = q11EdgeS001G028082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082F02LogValue : QI := ⟨((3495133620929 : Rat) / 1099511627776), ((218445851311 : Rat) / 68719476736)⟩
theorem q11EdgeS001G028082F02LogValue_exact : logI q11EdgeS001G028082F02LogArgument = q11EdgeS001G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082F02LogArgument q11EdgeS001G028082F02LogK q11EdgeS001G028082F02LogPositive q11EdgeS001G028082F02LogValue q11EdgeS001G028082F02LogK_exact q11EdgeS001G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02LogArgument = N3.frac (603776765839547776749240706641022507885279561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (603776765839547776749240706641022507885279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603776765839547776749240706641022507885279560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F02LogPositive.lo = N3.frac (3495133620929) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082F02LogPositive.hi = N3.frac (218445851311) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G028082F02LogValue.lo = N3.frac (3495133620929) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082F02LogValue.hi = N3.frac (218445851311) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495133620929 : Int) * 1099511627776 = (3495133620929 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082F02LogPositive.lo = q11EdgeS001G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218445851311 : Int) * 68719476736 = (218445851311 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G028082F02LogPositive.hi = q11EdgeS001G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082F02AtanMagnitude : Rat := ((24564490890152211191581 : Rat) / 602123863650000000000)
def q11EdgeS001G028082F02AtanReduced : Rat := ((602123863650000000000 : Rat) / 24564490890152211191581)
def q11EdgeS001G028082F02AtanRatio : Rat := ((602123863650000000000 : Rat) / 24564490890152211191581)
def q11EdgeS001G028082F02AtanDown : Rat := ((26951187077 : Rat) / 1099511627776)
def q11EdgeS001G028082F02AtanUp : Rat := ((13475593539 : Rat) / 549755813888)
def q11EdgeS001G028082F02AtanIndex : Nat := 0
theorem q11EdgeS001G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082F02AtanArgument = q11EdgeS001G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082F02AtanArgument = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (24564490890152211191581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24564490890152211191581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082F02AtanMagnitude = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24564490890152211191581 : Int) * 602123863650000000000 = (24564490890152211191581 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082F02AtanArgument = q11EdgeS001G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082F02AtanMagnitude = q11EdgeS001G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G028082F02AtanMagnitude = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (24564490890152211191581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23962367026502211191580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (24564490890152211191581 : Int) = (602123863650000000000 : Int) * 1 * (24564490890152211191581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082F02AtanMagnitude) = N3.frac (602123863650000000000) (24564490890152211191581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082F02AtanReduced = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hInt14 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 24564490890152211191581 = (602123863650000000000 : Int) * 24564490890152211191581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082F02AtanMagnitude) = q11EdgeS001G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082F02AtanIndex_exact : atIdx q11EdgeS001G028082F02AtanReduced = q11EdgeS001G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G028082F02AtanReduced = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24564490890152211191581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24564490890152211191580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 24564490890152211191581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19747499980952211191580 rfl
  have hBridge13 : q11EdgeS001G028082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082F02AtanIndex]
theorem q11EdgeS001G028082F02AtanRatio_exact : (q11EdgeS001G028082F02AtanReduced - (q11EdgeS001G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082F02AtanReduced * ((q11EdgeS001G028082F02AtanIndex : Rat) / 4)) = q11EdgeS001G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G028082F02AtanReduced = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 24564490890152211191581) * (24564490890152211191581 : Int) = (602123863650000000000 : Int) * 24564490890152211191581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082F02AtanReduced - ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (24564490890152211191581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24564490890152211191581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082F02AtanReduced * ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082F02AtanReduced * ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (24564490890152211191581 : Int) = (602123863650000000000 : Int) * 24564490890152211191581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F02AtanReduced - ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F02AtanReduced * ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (24564490890152211191581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082F02AtanRatio = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hInt35 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24564490890152211191581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 24564490890152211191581 = (602123863650000000000 : Int) * 24564490890152211191581 := rfl
  have hBridge38 : ((q11EdgeS001G028082F02AtanReduced - ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F02AtanReduced * ((q11EdgeS001G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082F02AtanDown_exact : rdn q11EdgeS001G028082F02AtanRatio = q11EdgeS001G028082F02AtanDown := by
  have hBridge1 : q11EdgeS001G028082F02AtanRatio = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hInt2 : 0 < (24564490890152211191581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26951187077 : Int) * 24564490890152211191581 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12831275912887381601263 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((26951187077 : Int)+1) * 24564490890152211191581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11733214977264829590317 rfl
  have hBridge5 : (rdn q11EdgeS001G028082F02AtanRatio) = N3.frac (26951187077) 1099511627776 := root129_rdn_cert (26951187077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26951187077 : Int) * 1099511627776 = (26951187077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082F02AtanRatio) = q11EdgeS001G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082F02AtanUp_exact : rup q11EdgeS001G028082F02AtanRatio = q11EdgeS001G028082F02AtanUp := by
  have hBridge1 : q11EdgeS001G028082F02AtanRatio = N3.frac (602123863650000000000) (24564490890152211191581) := rfl
  have hInt2 : 0 < (24564490890152211191581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26951187078 : Int)-1) * 24564490890152211191581 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12831275912887381601262 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (26951187078 : Int) * 24564490890152211191581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11733214977264829590318 rfl
  have hBridge5 : (rup q11EdgeS001G028082F02AtanRatio) = N3.frac (26951187078) 1099511627776 := root129_rup_cert (26951187078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F02AtanUp = N3.frac (13475593539) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26951187078 : Int) * 549755813888 = (13475593539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082F02AtanRatio) = q11EdgeS001G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082F02AtanH0 : Rat := ((8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G028082F02AtanH1 : Rat := ((2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G028082F02AtanH2 : Rat := ((1223899776364388474407002081417415285320088258566203653991703408856148786413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G028082F02AtanH3 : Rat := ((144621079848830622645275976461202625962555914344399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082F02AtanH4 : Rat := ((13291646717397185855532575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F02AtanP1 : Rat := ((726366484859451803929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082F02AtanP2 : Rat := ((527608270327076226713387634548812259837041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082F02AtanP3 : Rat := ((383236964700253768498255397737409268921544784855139963023534089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082F02AtanP4 : Rat := ((278370486917529144375735329488449480810330738445351205986406705649427805871875635681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082F02AtanP5 : Rat := ((202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082F02AtanP6 : Rat := ((146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082F02AtanH6_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 6 0 = q11EdgeS001G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082F02AtanH5_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 5 1 = q11EdgeS001G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-726366484859451803929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH6)) = q11EdgeS001G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 5 0 q11EdgeS001G028082F02AtanH6 q11EdgeS001G028082F02AtanH5 q11EdgeS001G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e213b792112c390a : q11EdgeS001G028082F02AtanH4 = N3.frac (13291646717397185855532575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanH4_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 4 2 = q11EdgeS001G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH4 = N3.frac (13291646717397185855532575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e213b792112c390a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-726366484859451803929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-726366484859451803929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH5) = N3.frac (-726366484859451803929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-726366484859451803929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291646717397185855532575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH5)) = N3.frac (13291646717397185855532575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291646717397185855532575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291646717397185855532575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH5)) = q11EdgeS001G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 4 1 q11EdgeS001G028082F02AtanH5 q11EdgeS001G028082F02AtanH4 q11EdgeS001G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fbe2402454566fa6 : q11EdgeS001G028082F02AtanH3 = N3.frac (144621079848830622645275976461202625962555914344399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanH3_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 3 3 = q11EdgeS001G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH3 = N3.frac (144621079848830622645275976461202625962555914344399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbe2402454566fa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH4 = N3.frac (13291646717397185855532575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e213b792112c390a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-726366484859451803929 : Int) * (13291646717397185855532575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9654606704109465269831711101341854768772487175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH4) = N3.frac (-9654606704109465269831711101341854768772487175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9654606704109465269831711101341854768772487175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144621079848830622645275976461202625962555914344399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH4)) = N3.frac (144621079848830622645275976461202625962555914344399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144621079848830622645275976461202625962555914344399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144621079848830622645275976461202625962555914344399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH4)) = q11EdgeS001G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 3 2 q11EdgeS001G028082F02AtanH4 q11EdgeS001G028082F02AtanH3 q11EdgeS001G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a14ee2a302a60d5 : q11EdgeS001G028082F02AtanH2 = N3.frac (1223899776364388474407002081417415285320088258566203653991703408856148786413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanH2_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 2 4 = q11EdgeS001G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH2 = N3.frac (1223899776364388474407002081417415285320088258566203653991703408856148786413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a14ee2a302a60d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH3 = N3.frac (144621079848830622645275976461202625962555914344399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbe2402454566fa6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-726366484859451803929 : Int) * (144621079848830622645275976461202625962555914344399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-105047905406373198844617319485449229671616393720056797313937727927343671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH3) = N3.frac (-105047905406373198844617319485449229671616393720056797313937727927343671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-105047905406373198844617319485449229671616393720056797313937727927343671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223899776364388474407002081417415285320088258566203653991703408856148786413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH3)) = N3.frac (1223899776364388474407002081417415285320088258566203653991703408856148786413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223899776364388474407002081417415285320088258566203653991703408856148786413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223899776364388474407002081417415285320088258566203653991703408856148786413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH3)) = q11EdgeS001G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 2 3 q11EdgeS001G028082F02AtanH3 q11EdgeS001G028082F02AtanH2 q11EdgeS001G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5131df96b980a4f5 : q11EdgeS001G028082F02AtanH1 = N3.frac (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanH1_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 1 5 = q11EdgeS001G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH1 = N3.frac (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5131df96b980a4f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH2 = N3.frac (1223899776364388474407002081417415285320088258566203653991703408856148786413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a14ee2a302a60d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-726366484859451803929 : Int) * (1223899776364388474407002081417415285320088258566203653991703408856148786413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-888999778378070029589811438423883864588864619149304315384122087758016092108633490838276975216677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH2) = N3.frac (-888999778378070029589811438423883864588864619149304315384122087758016092108633490838276975216677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-888999778378070029589811438423883864588864619149304315384122087758016092108633490838276975216677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH2)) = N3.frac (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH2)) = q11EdgeS001G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 1 4 q11EdgeS001G028082F02AtanH2 q11EdgeS001G028082F02AtanH1 q11EdgeS001G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c77d1e8dfd564d1 : q11EdgeS001G028082F02AtanH0 = N3.frac (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanH0_exact : hsum (-q11EdgeS001G028082F02AtanDown ^ 2) 0 6 = q11EdgeS001G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge8 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (-726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F02AtanH0 = N3.frac (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c77d1e8dfd564d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F02AtanH1 = N3.frac (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5131df96b980a4f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-726366484859451803929 : Int) * (2466176026710273075136660259187408808501534858702784644973448934946905767184531201785682933436528603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1791347611566190575229481613830887651260912380069207129255936764208961178238032439672880066697988821713794791071956281187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH1) = N3.frac (-1791347611566190575229481613830887651260912380069207129255936764208961178238032439672880066697988821713794791071956281187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1791347611566190575229481613830887651260912380069207129255936764208961178238032439672880066697988821713794791071956281187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH1)) = N3.frac (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F02AtanDown ^ 2)) * q11EdgeS001G028082F02AtanH1)) = q11EdgeS001G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F02AtanDown ^ 2) 0 5 q11EdgeS001G028082F02AtanH1 q11EdgeS001G028082F02AtanH0 q11EdgeS001G028082F02AtanH1_exact hBridge33
theorem q11EdgeS001G028082F02AtanP0_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_25d4747f0f424218 : q11EdgeS001G028082F02AtanP1 = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP1_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP1 = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25d4747f0f424218
  have hBridge2 : q11EdgeS001G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP0 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726366484859451803929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (726366484859451803929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP0 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 0 q11EdgeS001G028082F02AtanP0 q11EdgeS001G028082F02AtanP1 q11EdgeS001G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f68636157d07689 : q11EdgeS001G028082F02AtanP2 = N3.frac (527608270327076226713387634548812259837041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP2_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP2 = N3.frac (527608270327076226713387634548812259837041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f68636157d07689
  have hBridge2 : q11EdgeS001G028082F02AtanP1 = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25d4747f0f424218
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726366484859451803929 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (527608270327076226713387634548812259837041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP1 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (527608270327076226713387634548812259837041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527608270327076226713387634548812259837041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (527608270327076226713387634548812259837041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP1 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 1 q11EdgeS001G028082F02AtanP1 q11EdgeS001G028082F02AtanP2 q11EdgeS001G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_45b8942193502f43 : q11EdgeS001G028082F02AtanP3 = N3.frac (383236964700253768498255397737409268921544784855139963023534089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP3_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP3 = N3.frac (383236964700253768498255397737409268921544784855139963023534089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45b8942193502f43
  have hBridge2 : q11EdgeS001G028082F02AtanP2 = N3.frac (527608270327076226713387634548812259837041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f68636157d07689
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527608270327076226713387634548812259837041 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (383236964700253768498255397737409268921544784855139963023534089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP2 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (383236964700253768498255397737409268921544784855139963023534089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383236964700253768498255397737409268921544784855139963023534089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (383236964700253768498255397737409268921544784855139963023534089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP2 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 2 q11EdgeS001G028082F02AtanP2 q11EdgeS001G028082F02AtanP3 q11EdgeS001G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_899efa80a00f4ceb : q11EdgeS001G028082F02AtanP4 = N3.frac (278370486917529144375735329488449480810330738445351205986406705649427805871875635681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP4_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP4 = N3.frac (278370486917529144375735329488449480810330738445351205986406705649427805871875635681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_899efa80a00f4ceb
  have hBridge2 : q11EdgeS001G028082F02AtanP3 = N3.frac (383236964700253768498255397737409268921544784855139963023534089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45b8942193502f43
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383236964700253768498255397737409268921544784855139963023534089 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (278370486917529144375735329488449480810330738445351205986406705649427805871875635681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP3 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (278370486917529144375735329488449480810330738445351205986406705649427805871875635681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278370486917529144375735329488449480810330738445351205986406705649427805871875635681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (278370486917529144375735329488449480810330738445351205986406705649427805871875635681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP3 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 3 q11EdgeS001G028082F02AtanP3 q11EdgeS001G028082F02AtanP4 q11EdgeS001G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ea7eb711e3fbbd2 : q11EdgeS001G028082F02AtanP5 = N3.frac (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP5_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP5 = N3.frac (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ea7eb711e3fbbd2
  have hBridge2 : q11EdgeS001G028082F02AtanP4 = N3.frac (278370486917529144375735329488449480810330738445351205986406705649427805871875635681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_899efa80a00f4ceb
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278370486917529144375735329488449480810330738445351205986406705649427805871875635681 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP4 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP4 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 4 q11EdgeS001G028082F02AtanP4 q11EdgeS001G028082F02AtanP5 q11EdgeS001G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef45d500c5ce66e3 : q11EdgeS001G028082F02AtanP6 = N3.frac (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanP6_exact : (q11EdgeS001G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G028082F02AtanP6 = N3.frac (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef45d500c5ce66e3
  have hBridge2 : q11EdgeS001G028082F02AtanP5 = N3.frac (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ea7eb711e3fbbd2
  have hBridge3 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26951187077 : Int) * (26951187077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (726366484859451803929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F02AtanDown ^ 2) = (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanDown) := pow_two q11EdgeS001G028082F02AtanDown
  have hBridge10 : (q11EdgeS001G028082F02AtanDown ^ 2) = N3.frac (726366484859451803929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202198992070899659709595763980264181492530504413295603493481757545570718986051703198108849336779048390649 : Int) * (726366484859451803929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F02AtanP5 * (q11EdgeS001G028082F02AtanDown ^ 2)) = N3.frac (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F02AtanP5 * (q11EdgeS001G028082F02AtanDown ^ 2)) = q11EdgeS001G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F02AtanDown ^ 2) 5 q11EdgeS001G028082F02AtanP5 q11EdgeS001G028082F02AtanP6 q11EdgeS001G028082F02AtanP5_exact hBridge19
def q11EdgeS001G028082F02AtanSeries : QI := ⟨((3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Rat) / (45045 * 2 ^ 520)), ((3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082F02AtanShifted : QI := ⟨((3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Rat) / (45045 * 2 ^ 520)), ((3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082F02AtanPositive : QI := ⟨((4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G028082F02AtanValue : QI := ⟨((850081517453 : Rat) / 549755813888), ((425040758727 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_15a3e32cfe044ab1 : q11EdgeS001G028082F02AtanSeries.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14f6a910ac69ecec : q11EdgeS001G028082F02AtanSeries.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanSeries_exact : atser q11EdgeS001G028082F02AtanRatio = q11EdgeS001G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082F02AtanRatio q11EdgeS001G028082F02AtanDown q11EdgeS001G028082F02AtanUp q11EdgeS001G028082F02AtanH0 q11EdgeS001G028082F02AtanP6 q11EdgeS001G028082F02AtanSeries
    q11EdgeS001G028082F02AtanDown_exact q11EdgeS001G028082F02AtanUp_exact q11EdgeS001G028082F02AtanH0_exact q11EdgeS001G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02AtanDown = N3.frac (26951187077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F02AtanUp = N3.frac (13475593539) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F02AtanH0 = N3.frac (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c77d1e8dfd564d1
  have hBridge7 : q11EdgeS001G028082F02AtanP6 = N3.frac (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef45d500c5ce66e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26951187077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26951187077 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26951187077 : Int) * (8945704479959572072582530449376605256901169659773190264828978733649135049110116706952048269048979597103690696094498108266653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (241097354974947424325036400663197766305925068800663692216520979261432393587804337742367839367473077997497655317587171786317165203643281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) = N3.frac (241097354974947424325036400663197766305925068800663692216520979261432393587804337742367839367473077997497655317587171786317165203643281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26951187077 : Int) * (146870571112663553028015816147002658526082226691172008019285663340914283838844582550625546444919478288174800993951267345059921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) = N3.frac (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat)) = N3.frac (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((241097354974947424325036400663197766305925068800663692216520979261432393587804337742367839367473077997497655317587171786317165203643281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) - ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat))) = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((241097354974947424325036400663197766305925068800663692216520979261432393587804337742367839367473077997497655317587171786317165203643281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3958336238163227461417564083092705982752791175438499492513512136605021691962178063849878925612377135545838778465226151637951042645840917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3789094627110097600714043216551096455564751355643945678465793057213617658621676651295889527056334290126661510737420926274040365580272437952107893967630429622333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) + ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat))) = N3.frac (3789094627110097600714043216551096455564751355643945678465793057213617658621676651295889527056334290126661510737420926274040365580272437952107893967630429622333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13475593539 : Int) * 1099511627776 - (26951187077 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082F02AtanUp - q11EdgeS001G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3789094627110097600714043216551096455564751355643945678465793057213617658621676651295889527056334290126661510737420926274040365580272437952107893967630429622333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) + ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F02AtanUp - q11EdgeS001G028082F02AtanDown)) = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082F02AtanSeries.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15a3e32cfe044ab1
  have hBridge52 : q11EdgeS001G028082F02AtanSeries.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f6a910ac69ecec
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) - ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat))) = q11EdgeS001G028082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanH0) + ((q11EdgeS001G028082F02AtanDown * q11EdgeS001G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F02AtanUp - q11EdgeS001G028082F02AtanDown)) = q11EdgeS001G028082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3d57754efe5039e : q11EdgeS001G028082F02AtanShifted.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7bf02b75555b81 : q11EdgeS001G028082F02AtanShifted.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanShifted_exact : atanS q11EdgeS001G028082F02AtanReduced = q11EdgeS001G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082F02AtanReduced q11EdgeS001G028082F02AtanRatio q11EdgeS001G028082F02AtanIndex q11EdgeS001G028082F02AtanSeries q11EdgeS001G028082F02AtanShifted
    q11EdgeS001G028082F02AtanIndex_exact q11EdgeS001G028082F02AtanRatio_exact q11EdgeS001G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02AtanSeries.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15a3e32cfe044ab1
  have hBridge5 : q11EdgeS001G028082F02AtanSeries.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f6a910ac69ecec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082F02AtanSeries.lo) = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082F02AtanSeries.hi) = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082F02AtanShifted.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d57754efe5039e
  have hBridge17 : q11EdgeS001G028082F02AtanShifted.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7bf02b75555b81
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082F02AtanSeries.lo) = q11EdgeS001G028082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082F02AtanSeries.hi) = q11EdgeS001G028082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75674eb5e92a7057 : q11EdgeS001G028082F02AtanPositive.lo = N3.frac (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84632faadb2e5b20 : q11EdgeS001G028082F02AtanPositive.hi = N3.frac (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F02AtanPositive_exact : atanP q11EdgeS001G028082F02AtanMagnitude = q11EdgeS001G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082F02AtanMagnitude q11EdgeS001G028082F02AtanReduced q11EdgeS001G028082F02AtanShifted q11EdgeS001G028082F02AtanPositive
    q11EdgeS001G028082F02AtanReduced_exact q11EdgeS001G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02AtanMagnitude = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (24564490890152211191581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23962367026502211191580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082F02AtanShifted.lo = N3.frac (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d57754efe5039e
  have hBridge24 : q11EdgeS001G028082F02AtanShifted.hi = N3.frac (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7bf02b75555b81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3789094627250716764163027086613680502780784531886391281802136682704068383868001521271025869414653478539156506578315330386404126908597892016581434779252270600253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F02AtanShifted.hi) = N3.frac (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3789094627110097600686611946420625289257127636548113226005316214367828857138558012189216726731036396144181849782927152724707702845508420721256893242094752067523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F02AtanShifted.lo) = N3.frac (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082F02AtanPositive.lo = N3.frac (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75674eb5e92a7057
  have hBridge46 : q11EdgeS001G028082F02AtanPositive.hi = N3.frac (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84632faadb2e5b20
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F02AtanShifted.hi) = q11EdgeS001G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F02AtanShifted.lo) = q11EdgeS001G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082F02AtanValue_exact : atanI q11EdgeS001G028082F02AtanArgument = q11EdgeS001G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082F02AtanArgument q11EdgeS001G028082F02AtanMagnitude q11EdgeS001G028082F02AtanPositive q11EdgeS001G028082F02AtanValue
    q11EdgeS001G028082F02AtanMagnitude_exact q11EdgeS001G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02AtanArgument = N3.frac (24564490890152211191581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (24564490890152211191581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24564490890152211191581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F02AtanPositive.lo = N3.frac (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75674eb5e92a7057
  have hBridge10 : q11EdgeS001G028082F02AtanPositive.hi = N3.frac (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84632faadb2e5b20
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700163034906 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82642402306237371794532665130812276877128655510972040712516944100276977637729905862969409780366175070390540039284824360655431591713471575559363912593455040112748749737951232 rfl
  have hInt13 : (4560003351123260946736723488477939606112510392973488749348359217205554841361918939201091576247003885577884290473879484803325671603974199766529293313660224267992695463763186807 : Int) * 1099511627776 < ((1700163034906 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2866355196347396838900349932741171799354844163769225028132980249417529959543241400631368616396040880106843273691234043611548394830474679026184306592675383359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G028082F02AtanPositive.lo) = N3.frac (1700163034906) 1099511627776 := root129_rdn_cert (1700163034906 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700163034908 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82642419093798551976973823870525820666965075557751895502620489221411961500118577048734388873513050814756894730040741114969611894843157868724594826153551545878453218101428223 rfl
  have hInt17 : (4560003351125943044443508254993566770954201528362336700273739442407612250784695686435042021888025339903839231352354220611394465948488333399590319723014922622409990781621562249 : Int) * 1099511627776 ≤ (1700163034908 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2866355179559835658717908774001458255565007743722445173342876704296394975680852729445603637302894004362476919000478126857234214527344992733019075679115286854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G028082F02AtanPositive.hi) = N3.frac (1700163034908) 1099511627776 := root129_rup_cert (1700163034908 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082F02AtanValue.lo = N3.frac (850081517453) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082F02AtanValue.hi = N3.frac (425040758727) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700163034906 : Int) * 549755813888 = (850081517453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082F02AtanPositive.lo) = q11EdgeS001G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700163034908 : Int) * 274877906944 = (425040758727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082F02AtanPositive.hi) = q11EdgeS001G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082F02 : EV := ⟨⟨((3379225902943 : Rat) / 1099511627776), ((3379225903059 : Rat) / 1099511627776)⟩, ⟨((3495133620929 : Rat) / 2199023255552), ((218445851311 : Rat) / 137438953472)⟩, ⟨((850081517453 : Rat) / 549755813888), ((425040758727 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082F02AtU_exact : edge q11EdgeS001G028082F02U q11EdgeS001G028082Y = q11EdgeS001G028082F02 := by
  refine q11Edge082_exact q11EdgeS001G028082F02U q11EdgeS001G028082Y q11EdgeS001G028082F02LogArgument q11EdgeS001G028082F02AtanArgument q11EdgeS001G028082F02LogValue q11EdgeS001G028082F02AtanValue q11EdgeS001G028082F02
    q11EdgeS001G028082F02LogArgument_exact q11EdgeS001G028082F02AtanArgument_exact q11EdgeS001G028082F02LogValue_exact q11EdgeS001G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F02U = N3.frac (24564490890152211191581) (5013827087476470845000) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (5013827087476470845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013827087476470844999 rfl
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (24564490890152211191581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24564490890152211191581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082F02LogValue.lo = N3.frac (3495133620929) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082F02LogValue.hi = N3.frac (218445851311) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495133620929 : Int) * (2199023255552 : Int) = (3495133620929 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) = N3.frac (3495133620929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218445851311 : Int) * (137438953472 : Int) = (218445851311 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) = N3.frac (218445851311) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082F02AtanValue.lo = N3.frac (850081517453) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082F02AtanValue.hi = N3.frac (425040758727) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495133620929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296110365377 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296110365377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24564490890152211191581 : Int) * (1296110365377 : Int) * (11025522364677311205771512381440000 : Int) = (31838291262935170418664518456291037 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (31838291262935170418664518456291037) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (850081517453 : Int) * (4306844673702074689754497024 : Int) = (799772449541023855130390625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.lo) = N3.frac (799772449541023855130390625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31838291262935170418664518456291037 : Int) * 4306844673702074689754497024 + (799772449541023855130390625 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (33885708733760191487798318456291037 : Int) * 11025522364677311205771512381440000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.lo)) = N3.frac (33885708733760191487798318456291037) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218445851311 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81006897839 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (81006897839) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24564490890152211191581 : Int) * (81006897839 : Int) * (689095147792331950360719523840000 : Int) = (1989893204005606343156354523893459 : Int) * 5013827087476470845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (1989893204005606343156354523893459) (689095147792331950360719523840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (425040758727 : Int) * (2153422336851037344877248512 : Int) = (399886224770982336833671875 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.hi) = N3.frac (399886224770982336833671875) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1989893204005606343156354523893459 : Int) * 2153422336851037344877248512 + (399886224770982336833671875 : Int) * 689095147792331950360719523840000) * (689095147792331950360719523840000 : Int) = (2117856795932320690943129523893459 : Int) * 689095147792331950360719523840000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.hi)) = N3.frac (2117856795932320690943129523893459) (689095147792331950360719523840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3379225902943 : Int) * 11025522364677311205771512381440000 ≤ (33885708733760191487798318456291037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5160459829937368153893364891123712 rfl
  have hInt80 : (33885708733760191487798318456291037 : Int) * 1099511627776 < ((3379225902943 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5865062534739943051878147490316287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.lo))) = N3.frac (3379225902943) 1099511627776 := root129_rdn_cert (3379225902943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689095147792331950360719523840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3379225903059 : Int)-1) * 689095147792331950360719523840000 < (2117856795932320690943129523893459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580868422716501660825230386397183 rfl
  have hInt84 : (2117856795932320690943129523893459 : Int) * 1099511627776 ≤ (3379225903059 : Int) * 689095147792331950360719523840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108226725075830289535489137442816 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.hi))) = N3.frac (3379225903059) 1099511627776 := root129_rup_cert (3379225903059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082F02.g.lo = N3.frac (3379225902943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3379225902943 : Int) * 1099511627776 = (3379225902943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.lo))) = q11EdgeS001G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082F02.g.hi = N3.frac (3379225903059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3379225903059 : Int) * 1099511627776 = (3379225903059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F02AtanValue.hi))) = q11EdgeS001G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082F02.l.lo = N3.frac (3495133620929) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495133620929 : Int) * 2199023255552 = (3495133620929 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.lo) = q11EdgeS001G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082F02.l.hi = N3.frac (218445851311) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218445851311 : Int) * 137438953472 = (218445851311 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F02LogValue.hi) = q11EdgeS001G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082F02.a.lo = N3.frac (850081517453) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850081517453 : Int) * 549755813888 = (850081517453 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082F02AtanValue.lo = q11EdgeS001G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082F02.a.hi = N3.frac (425040758727) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425040758727 : Int) * 274877906944 = (425040758727 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082F02AtanValue.hi = q11EdgeS001G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082F02_exact : edge (q11EdgeS001G028082X + frequencyEdge 2) q11EdgeS001G028082Y = q11EdgeS001G028082F02 := by
  rw [q11EdgeS001G028082F02U_exact]
  exact q11EdgeS001G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
