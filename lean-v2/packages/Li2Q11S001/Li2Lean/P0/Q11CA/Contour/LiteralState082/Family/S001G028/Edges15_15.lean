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
def q11EdgeS001G028082E2U : Rat := ((2002268996508092389081 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082E2LogArgument : Rat := ((4371634281554327083101568341194038288024561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082E2AtanArgument : Rat := ((2002268996508092389081 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082E2U_exact : q11EdgeS001G028082X - 2 = q11EdgeS001G028082E2U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 1 - (2 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (2002268996508092389081 : Int) * 5013827087476470845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082X - (2 : Rat)) = N3.frac (2002268996508092389081) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082E2U = N3.frac (2002268996508092389081) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2002268996508092389081 : Int) * 5013827087476470845000 = (2002268996508092389081 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - (2 : Rat)) = q11EdgeS001G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082E2LogArgument_exact : q11EdgeS001G028082E2U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082E2LogArgument := by
  have hBridge1 : q11EdgeS001G028082E2U = N3.frac (2002268996508092389081) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002268996508092389081 : Int) * (2002268996508092389081 : Int) * (25138462063112790426880581496135014025000000 : Int) = (4009081134377523291779068341194038288024561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082E2U * q11EdgeS001G028082E2U) = N3.frac (4009081134377523291779068341194038288024561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2U ^ 2) = (q11EdgeS001G028082E2U * q11EdgeS001G028082E2U) := pow_two q11EdgeS001G028082E2U
  have hBridge8 : (q11EdgeS001G028082E2U ^ 2) = N3.frac (4009081134377523291779068341194038288024561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4009081134377523291779068341194038288024561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082E2U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082E2LogArgument = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 = (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082E2U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082E2AtanArgument_exact : q11EdgeS001G028082E2U / q11EdgeS001G028082Y = q11EdgeS001G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G028082E2U = N3.frac (2002268996508092389081) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2002268996508092389081 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (2002268996508092389081 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082E2U / q11EdgeS001G028082Y) = N3.frac (2002268996508092389081) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082E2AtanArgument = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2002268996508092389081 : Int) * 602123863650000000000 = (2002268996508092389081 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082E2U / q11EdgeS001G028082Y) = q11EdgeS001G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082E2LogK : Int := -2
def q11EdgeS001G028082E2LogDown : Rat := ((764830038191 : Rat) / 1099511627776)
def q11EdgeS001G028082E2LogUp : Rat := ((47801877387 : Rat) / 68719476736)
def q11EdgeS001G028082E2LogY : Rat := ((-334681589585 : Rat) / 1864341665967)
theorem q11EdgeS001G028082E2LogK_exact : logRed q11EdgeS001G028082E2LogArgument = q11EdgeS001G028082E2LogK := by
  have hBridge1 : q11EdgeS001G028082E2LogArgument = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1477062325237393284436483457507475935286959 : Int) * 4371634281554327083101568341194038288024561 + (256864412818441547509777634652824095760751 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082E2LogArgument.num = (4371634281554327083101568341194038288024561 : Int) ∧ q11EdgeS001G028082E2LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (-1477062325237393284436483457507475935286959) (256864412818441547509777634652824095760751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4371634281554327083101568341194038288024561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4371634281554327083101568341194038288024561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4371634281554327083101568341194038288024561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3142307757889098803360072687016876753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4371634281554327083101568341194038288024561 : Int) * 8 * (3142307757889098803360072687016876753125000 : Int) = (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G028082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4371634281554327083101568341194038288024561) (3142307757889098803360072687016876753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3142307757889098803360072687016876753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142307757889098803360072687016876753124999 rfl
  have hInt42 : (4 : Int) * 3142307757889098803360072687016876753125000 < (4371634281554327083101568341194038288024561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545671813106586035864414275514607851573682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4371634281554327083101568341194038288024561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G028082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G028082E2LogDown_exact : rdn (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK) = q11EdgeS001G028082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G028082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G028082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G028082E2LogArgument = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := rfl
  have hInt11 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4371634281554327083101568341194038288024561 : Int) * 4 * (6284615515778197606720145374033753506250000 : Int) = (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK) = N3.frac (4371634281554327083101568341194038288024561) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6284615515778197606720145374033753506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (764830038191 : Int) * 6284615515778197606720145374033753506250000 ≤ (4371634281554327083101568341194038288024561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4772423884413844893457519624485735384056336 rfl
  have hInt19 : (4371634281554327083101568341194038288024561 : Int) * 1099511627776 < ((764830038191 : Int)+1) * 6284615515778197606720145374033753506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512191631364352713262625749548018122193663 rfl
  have hBridge20 : (rdn (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK)) = N3.frac (764830038191) 1099511627776 := root129_rdn_cert (764830038191 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G028082E2LogDown = N3.frac (764830038191) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (764830038191 : Int) * 1099511627776 = (764830038191 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK)) = q11EdgeS001G028082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G028082E2LogUp_exact : rup (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK) = q11EdgeS001G028082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G028082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G028082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G028082E2LogArgument = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := rfl
  have hInt18 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6284615515778197606720145374033753506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4371634281554327083101568341194038288024561 : Int) * 4 * (6284615515778197606720145374033753506250000 : Int) = (4371634281554327083101568341194038288024561 : Int) * 25138462063112790426880581496135014025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK) = N3.frac (4371634281554327083101568341194038288024561) (6284615515778197606720145374033753506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6284615515778197606720145374033753506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((764830038192 : Int)-1) * 6284615515778197606720145374033753506250000 < (4371634281554327083101568341194038288024561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4772423884413844893457519624485735384056335 rfl
  have hInt26 : (4371634281554327083101568341194038288024561 : Int) * 1099511627776 ≤ (764830038192 : Int) * 6284615515778197606720145374033753506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1512191631364352713262625749548018122193664 rfl
  have hBridge27 : (rup (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK)) = N3.frac (764830038192) 1099511627776 := root129_rup_cert (764830038192 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G028082E2LogUp = N3.frac (47801877387) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (764830038192 : Int) * 68719476736 = (47801877387 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G028082E2LogArgument / pow2z q11EdgeS001G028082E2LogK)) = q11EdgeS001G028082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G028082E2LogY_exact : logCoordinate q11EdgeS001G028082E2LogDown = q11EdgeS001G028082E2LogY := by
  have hBridge1 : q11EdgeS001G028082E2LogDown = N3.frac (764830038191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((764830038191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-334681589585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082E2LogDown - (1 : Rat)) = N3.frac (-334681589585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((764830038191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1864341665967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082E2LogDown + (1 : Rat)) = N3.frac (1864341665967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-334681589585 : Int) * 1099511627776 * (1864341665967 : Int) = (-334681589585 : Int) * 1099511627776 * (1864341665967 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082E2LogDown - (1 : Rat)) / (q11EdgeS001G028082E2LogDown + (1 : Rat))) = N3.frac (-334681589585) (1864341665967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082E2LogDown = ((q11EdgeS001G028082E2LogDown - (1 : Rat)) / (q11EdgeS001G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082E2LogDown = N3.frac (-334681589585) (1864341665967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt23 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-334681589585 : Int) * 1864341665967 = (-334681589585 : Int) * 1864341665967 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082E2LogDown = q11EdgeS001G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082E2LogH0 : Rat := ((1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588 : Rat) / 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313)
def q11EdgeS001G028082E2LogH1 : Rat := ((181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699 : Rat) / 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217)
def q11EdgeS001G028082E2LogH2 : Rat := ((157601172623814699882983633330272872840120943536560302251129450488460168928 : Rat) / 769829357398101193173926610353091133727462797567379355345063693699255732765)
def q11EdgeS001G028082E2LogH3 : Rat := ((45436490871620796459020415175350682548281828257277 : Rat) / 310078384834586193419144391705290344763590926126639)
def q11EdgeS001G028082E2LogH4 : Rat := ((1453391637767814092249852 : Rat) / 12744489440688899688831993)
def q11EdgeS001G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082E2LogP1 : Rat := ((112011766407142380472225 : Rat) / 3475769847460609006045089)
def q11EdgeS001G028082E2LogP2 : Rat := ((12546635813648230266040590375290021013996450625 : Rat) / 12080976032516345198148482793712610834945101017921)
def q11EdgeS001G028082E2LogP3 : Rat := ((1405370839953852346960668406022672695336543288097912142349461396390625 : Rat) / 41990692221714610536759633291986789112407061685493419382458019656323039969)
def q11EdgeS001G028082E2LogP4 : Rat := ((157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625 : Rat) / 145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241)
def q11EdgeS001G028082E2LogP5 : Rat := ((17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625 : Rat) / 507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449)
def q11EdgeS001G028082E2LogP6 : Rat := ((1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625 : Rat) / 1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961)
theorem q11EdgeS001G028082E2LogH6_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 6 0 = q11EdgeS001G028082E2LogH6 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082E2LogH5_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 5 1 = q11EdgeS001G028082E2LogH5 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3475769847460609006045089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH6)) = q11EdgeS001G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 5 0 q11EdgeS001G028082E2LogH6 q11EdgeS001G028082E2LogH5 q11EdgeS001G028082E2LogH6_exact hBridge32
theorem q11EdgeS001G028082E2LogH4_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 4 2 = q11EdgeS001G028082E2LogH4 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH4 = N3.frac (1453391637767814092249852) (12744489440688899688831993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38233468322066699066495979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (1 : Int) * (38233468322066699066495979 : Int) = (112011766407142380472225 : Int) * 3475769847460609006045089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH5) = N3.frac (112011766407142380472225) (38233468322066699066495979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38233468322066699066495979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12744489440688899688831993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38233468322066699066495979 + (112011766407142380472225 : Int) * 9) * (12744489440688899688831993 : Int) = (1453391637767814092249852 : Int) * 9 * 38233468322066699066495979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH5)) = N3.frac (1453391637767814092249852) (12744489440688899688831993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12744489440688899688831993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12744489440688899688831993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453391637767814092249852 : Int) * 12744489440688899688831993 = (1453391637767814092249852 : Int) * 12744489440688899688831993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH5)) = q11EdgeS001G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 4 1 q11EdgeS001G028082E2LogH5 q11EdgeS001G028082E2LogH4 q11EdgeS001G028082E2LogH5_exact hBridge32
theorem q11EdgeS001G028082E2LogH3_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 3 3 = q11EdgeS001G028082E2LogH3 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH3 = N3.frac (45436490871620796459020415175350682548281828257277) (310078384834586193419144391705290344763590926126639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH4 = N3.frac (1453391637767814092249852) (12744489440688899688831993) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12744489440688899688831993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44296912119226599059877770243612906394798703732377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (1453391637767814092249852 : Int) * (44296912119226599059877770243612906394798703732377 : Int) = (162796964627742485591806418819682307640446360700 : Int) * 3475769847460609006045089 * 12744489440688899688831993 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH4) = N3.frac (162796964627742485591806418819682307640446360700) (44296912119226599059877770243612906394798703732377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44296912119226599059877770243612906394798703732377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310078384834586193419144391705290344763590926126639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44296912119226599059877770243612906394798703732377 + (162796964627742485591806418819682307640446360700 : Int) * 7) * (310078384834586193419144391705290344763590926126639 : Int) = (45436490871620796459020415175350682548281828257277 : Int) * 7 * 44296912119226599059877770243612906394798703732377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH4)) = N3.frac (45436490871620796459020415175350682548281828257277) (310078384834586193419144391705290344763590926126639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310078384834586193419144391705290344763590926126639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310078384834586193419144391705290344763590926126639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45436490871620796459020415175350682548281828257277 : Int) * 310078384834586193419144391705290344763590926126639 = (45436490871620796459020415175350682548281828257277 : Int) * 310078384834586193419144391705290344763590926126639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH4)) = q11EdgeS001G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 3 2 q11EdgeS001G028082E2LogH4 q11EdgeS001G028082E2LogH3 q11EdgeS001G028082E2LogH4_exact hBridge32
theorem q11EdgeS001G028082E2LogH2_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 2 4 = q11EdgeS001G028082E2LogH2 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH2 = N3.frac (157601172623814699882983633330272872840120943536560302251129450488460168928) (769829357398101193173926610353091133727462797567379355345063693699255732765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH3 = N3.frac (45436490871620796459020415175350682548281828257277) (310078384834586193419144391705290344763590926126639) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310078384834586193419144391705290344763590926126639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153965871479620238634785322070618226745492559513475871069012738739851146553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (45436490871620796459020415175350682548281828257277 : Int) * (153965871479620238634785322070618226745492559513475871069012738739851146553 : Int) = (727060228838892249639662251930929218925676804616886236423342349721804475 : Int) * 3475769847460609006045089 * 310078384834586193419144391705290344763590926126639 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH3) = N3.frac (727060228838892249639662251930929218925676804616886236423342349721804475) (153965871479620238634785322070618226745492559513475871069012738739851146553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153965871479620238634785322070618226745492559513475871069012738739851146553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (769829357398101193173926610353091133727462797567379355345063693699255732765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153965871479620238634785322070618226745492559513475871069012738739851146553 + (727060228838892249639662251930929218925676804616886236423342349721804475 : Int) * 5) * (769829357398101193173926610353091133727462797567379355345063693699255732765 : Int) = (157601172623814699882983633330272872840120943536560302251129450488460168928 : Int) * 5 * 153965871479620238634785322070618226745492559513475871069012738739851146553 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH3)) = N3.frac (157601172623814699882983633330272872840120943536560302251129450488460168928) (769829357398101193173926610353091133727462797567379355345063693699255732765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (769829357398101193173926610353091133727462797567379355345063693699255732765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (769829357398101193173926610353091133727462797567379355345063693699255732765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157601172623814699882983633330272872840120943536560302251129450488460168928 : Int) * 769829357398101193173926610353091133727462797567379355345063693699255732765 = (157601172623814699882983633330272872840120943536560302251129450488460168928 : Int) * 769829357398101193173926610353091133727462797567379355345063693699255732765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH3)) = q11EdgeS001G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 2 3 q11EdgeS001G028082E2LogH3 q11EdgeS001G028082E2LogH2 q11EdgeS001G028082E2LogH3_exact hBridge32
theorem q11EdgeS001G028082E2LogH1_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 1 5 = q11EdgeS001G028082E2LogH1 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH1 = N3.frac (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699) (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH2 = N3.frac (157601172623814699882983633330272872840120943536560302251129450488460168928) (769829357398101193173926610353091133727462797567379355345063693699255732765) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (769829357398101193173926610353091133727462797567379355345063693699255732765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (157601172623814699882983633330272872840120943536560302251129450488460168928 : Int) * (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) = (3530637146686090955585393090008980075218390457213742567377935255483675406557409463492214382404960 : Int) * 3475769847460609006045089 * 769829357398101193173926610353091133727462797567379355345063693699255732765 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH2) = N3.frac (3530637146686090955585393090008980075218390457213742567377935255483675406557409463492214382404960) (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 + (3530637146686090955585393090008980075218390457213742567377935255483675406557409463492214382404960 : Int) * 3) * (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) = (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699 : Int) * 3 * 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH2)) = N3.frac (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699) (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699 : Int) * 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 = (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699 : Int) * 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH2)) = q11EdgeS001G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 1 4 q11EdgeS001G028082E2LogH2 q11EdgeS001G028082E2LogH1 q11EdgeS001G028082E2LogH2_exact hBridge32
theorem q11EdgeS001G028082E2LogH0_exact : hsum (q11EdgeS001G028082E2LogY ^ 2) 0 6 = q11EdgeS001G028082E2LogH0 := by
  have hBridge1 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt2 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge6 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge8 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E2LogH0 = N3.frac (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588) (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E2LogH1 = N3.frac (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699) (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217) := rfl
  have hInt19 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112011766407142380472225 : Int) * (181913948355639213450527080531820412852796103834999899523164472577099882406632953453418482604047699 : Int) * (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) = (20376502689412822332060841969010759032342968854086601184932837006924405035570809913590863398445928101167554752080044660275 : Int) * 3475769847460609006045089 * 535149933626859367484825062325434298332733140133358470867359611964848621000226631969778804664928217 := rfl
  have hBridge23 : ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH1) = N3.frac (20376502689412822332060841969010759032342968854086601184932837006924405035570809913590863398445928101167554752080044660275) (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 + (20376502689412822332060841969010759032342968854086601184932837006924405035570809913590863398445928101167554752080044660275 : Int) * 1) * (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) = (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588 : Int) * 1 * 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH1)) = N3.frac (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588) (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588 : Int) * 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 = (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588 : Int) * 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082E2LogY ^ 2) * q11EdgeS001G028082E2LogH1)) = q11EdgeS001G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 0 5 q11EdgeS001G028082E2LogH1 q11EdgeS001G028082E2LogH0 q11EdgeS001G028082E2LogH1_exact hBridge32
theorem q11EdgeS001G028082E2LogP0_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082E2LogP0 := by
  have hBridge1 : q11EdgeS001G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082E2LogP1_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082E2LogP1 := by
  have hBridge1 : q11EdgeS001G028082E2LogP1 = N3.frac (112011766407142380472225) (3475769847460609006045089) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112011766407142380472225 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP0 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112011766407142380472225 : Int) * 3475769847460609006045089 = (112011766407142380472225 : Int) * 3475769847460609006045089 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP0 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 0 q11EdgeS001G028082E2LogP0 q11EdgeS001G028082E2LogP1 q11EdgeS001G028082E2LogP0_exact hBridge19
theorem q11EdgeS001G028082E2LogP2_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082E2LogP2 := by
  have hBridge1 : q11EdgeS001G028082E2LogP2 = N3.frac (12546635813648230266040590375290021013996450625) (12080976032516345198148482793712610834945101017921) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP1 = N3.frac (112011766407142380472225) (3475769847460609006045089) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12080976032516345198148482793712610834945101017921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112011766407142380472225 : Int) * (112011766407142380472225 : Int) * (12080976032516345198148482793712610834945101017921 : Int) = (12546635813648230266040590375290021013996450625 : Int) * 3475769847460609006045089 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP1 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (12546635813648230266040590375290021013996450625) (12080976032516345198148482793712610834945101017921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12080976032516345198148482793712610834945101017921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12080976032516345198148482793712610834945101017921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12546635813648230266040590375290021013996450625 : Int) * 12080976032516345198148482793712610834945101017921 = (12546635813648230266040590375290021013996450625 : Int) * 12080976032516345198148482793712610834945101017921 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP1 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 1 q11EdgeS001G028082E2LogP1 q11EdgeS001G028082E2LogP2 q11EdgeS001G028082E2LogP1_exact hBridge19
theorem q11EdgeS001G028082E2LogP3_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082E2LogP3 := by
  have hBridge1 : q11EdgeS001G028082E2LogP3 = N3.frac (1405370839953852346960668406022672695336543288097912142349461396390625) (41990692221714610536759633291986789112407061685493419382458019656323039969) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP2 = N3.frac (12546635813648230266040590375290021013996450625) (12080976032516345198148482793712610834945101017921) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (12080976032516345198148482793712610834945101017921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41990692221714610536759633291986789112407061685493419382458019656323039969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12546635813648230266040590375290021013996450625 : Int) * (112011766407142380472225 : Int) * (41990692221714610536759633291986789112407061685493419382458019656323039969 : Int) = (1405370839953852346960668406022672695336543288097912142349461396390625 : Int) * 12080976032516345198148482793712610834945101017921 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP2 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (1405370839953852346960668406022672695336543288097912142349461396390625) (41990692221714610536759633291986789112407061685493419382458019656323039969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41990692221714610536759633291986789112407061685493419382458019656323039969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41990692221714610536759633291986789112407061685493419382458019656323039969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1405370839953852346960668406022672695336543288097912142349461396390625 : Int) * 41990692221714610536759633291986789112407061685493419382458019656323039969 = (1405370839953852346960668406022672695336543288097912142349461396390625 : Int) * 41990692221714610536759633291986789112407061685493419382458019656323039969 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP2 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 2 q11EdgeS001G028082E2LogP2 q11EdgeS001G028082E2LogP3 q11EdgeS001G028082E2LogP2_exact hBridge19
theorem q11EdgeS001G028082E2LogP4_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082E2LogP4 := by
  have hBridge1 : q11EdgeS001G028082E2LogP4 = N3.frac (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625) (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP3 = N3.frac (1405370839953852346960668406022672695336543288097912142349461396390625) (41990692221714610536759633291986789112407061685493419382458019656323039969) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (41990692221714610536759633291986789112407061685493419382458019656323039969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1405370839953852346960668406022672695336543288097912142349461396390625 : Int) * (112011766407142380472225 : Int) * (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 : Int) = (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625 : Int) * 41990692221714610536759633291986789112407061685493419382458019656323039969 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP3 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625) (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625 : Int) * 145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 = (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625 : Int) * 145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP3 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 3 q11EdgeS001G028082E2LogP3 q11EdgeS001G028082E2LogP4 q11EdgeS001G028082E2LogP3_exact hBridge19
theorem q11EdgeS001G028082E2LogP5_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082E2LogP5 := by
  have hBridge1 : q11EdgeS001G028082E2LogP5 = N3.frac (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625) (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP4 = N3.frac (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625) (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157418070240320389111370980306364830407005111209685668821915337047634998159326880098062890625 : Int) * (112011766407142380472225 : Int) * (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 : Int) = (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625 : Int) * 145949981898234372950406835179663899545290856400006855691098075990413260272789081446303310363162241 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP4 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625) (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625 : Int) * 507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 = (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625 : Int) * 507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP4 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 4 q11EdgeS001G028082E2LogP4 q11EdgeS001G028082E2LogP5 q11EdgeS001G028082E2LogP4_exact hBridge19
theorem q11EdgeS001G028082E2LogP6_exact : (q11EdgeS001G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082E2LogP6 := by
  have hBridge1 : q11EdgeS001G028082E2LogP6 = N3.frac (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625) (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961) := rfl
  have hBridge2 : q11EdgeS001G028082E2LogP5 = N3.frac (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625) (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449) := rfl
  have hBridge3 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hInt4 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge8 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge10 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge9.trans hBridge8
  have hInt11 : (507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17632676112021899037159797589832107427162808653000849758657967302231043710738209770257679724859188383049936025390625 : Int) * (112011766407142380472225 : Int) * (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 : Int) = (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625 : Int) * 507288546319304732134420970513704278923630683495006938518292554464475108071835922373688606921636533890965155804707068284449 * 3475769847460609006045089 := rfl
  have hBridge15 : (q11EdgeS001G028082E2LogP5 * (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625) (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625 : Int) * 1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 = (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625 : Int) * 1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 := rfl
  have hBridge19 : (q11EdgeS001G028082E2LogP5 * (q11EdgeS001G028082E2LogY ^ 2)) = q11EdgeS001G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2LogY ^ 2) 5 q11EdgeS001G028082E2LogP5 q11EdgeS001G028082E2LogP6 q11EdgeS001G028082E2LogP5_exact hBridge19
def q11EdgeS001G028082E2LogPositive : QI := ⟨((-120208376881 : Rat) / 68719476736), ((-480833507295 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082E2LogPositive_exact : logPos q11EdgeS001G028082E2LogArgument q11EdgeS001G028082E2LogK = q11EdgeS001G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082E2LogArgument q11EdgeS001G028082E2LogK q11EdgeS001G028082E2LogDown q11EdgeS001G028082E2LogUp q11EdgeS001G028082E2LogY q11EdgeS001G028082E2LogH0 q11EdgeS001G028082E2LogP6 q11EdgeS001G028082E2LogPositive
    q11EdgeS001G028082E2LogDown_exact q11EdgeS001G028082E2LogUp_exact q11EdgeS001G028082E2LogY_exact q11EdgeS001G028082E2LogH0_exact q11EdgeS001G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2LogDown = N3.frac (764830038191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082E2LogUp = N3.frac (47801877387) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G028082E2LogY = N3.frac (-334681589585) (1864341665967) := rfl
  have hBridge7 : q11EdgeS001G028082E2LogH0 = N3.frac (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588) (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313) := rfl
  have hBridge8 : q11EdgeS001G028082E2LogP6 = N3.frac (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625) (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (764830038191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764830038190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1864341665967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1864341665966 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-334681589585 : Int) * 1 < (0 : Int) * 1864341665967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334681589584 rfl
  have hBridge16 : q11EdgeS001G028082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082E2LogY) = N3.frac (334681589585) (1864341665967) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-334681589585) (1864341665967))
  have hInt18 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-334681589585 : Int) * (1880434505860196840158271067185926448418988808335778709085338870043333134632302525283782422111113219034706459369339295036588 : Int) * (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) = (-629346809531774676245164323751100196497760684472143316785480494444490471330439823650585954253428823640441837105597691874048572574735980 : Int) * 1864341665967 * 1860058003170784017826210225216915689386645839481692107900406033036408729596731715370191558712667290933538904617259250376313 := rfl
  have hBridge22 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0) = N3.frac (-629346809531774676245164323751100196497760684472143316785480494444490471330439823650585954253428823640441837105597691874048572574735980) (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-629346809531774676245164323751100196497760684472143316785480494444490471330439823650585954253428823640441837105597691874048572574735980 : Int) * (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) = (-1258693619063549352490328647502200392995521368944286633570960988888980942660879647301171908506857647280883674211195383748097145149471960 : Int) * 1 * 3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) = N3.frac (-1258693619063549352490328647502200392995521368944286633570960988888980942660879647301171908506857647280883674211195383748097145149471960) (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3287241218457034287510741752726712223082171527679132411088553890502014669809965044649597005798909754294631913990080060795322576697451298342167839241648800834287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334681589585 : Int) * (1975067197792596468170301615348127700283516001911915873227270136418911636737765095615057880149187837328955731605957592504785531777587890625 : Int) * (3287241218457034287510741752726712223082171527679132411088553890502014669809965044649597005798909754294631913990080060795322576697451298342167839241648800834287 : Int) = (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 1864341665967 * 1763218233258763895055425404660532465638714689888398383225787454534348027498087643746859165053148636083417243639950291083308833963055616149571520961 := rfl
  have hBridge32 : ((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) = N3.frac (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625) (3287241218457034287510741752726712223082171527679132411088553890502014669809965044649597005798909754294631913990080060795322576697451298342167839241648800834287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1864341665967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-334681589585 : Int) * (-334681589585 : Int) * (3475769847460609006045089 : Int) = (112011766407142380472225 : Int) * 1864341665967 * 1864341665967 := rfl
  have hBridge37 : (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) = N3.frac (112011766407142380472225) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082E2LogY ^ 2) = (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogY) := pow_two q11EdgeS001G028082E2LogY
  have hBridge39 : (q11EdgeS001G028082E2LogY ^ 2) = N3.frac (112011766407142380472225) (3475769847460609006045089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3475769847460609006045089 - (112011766407142380472225 : Int) * 1) * (3475769847460609006045089 : Int) = (3363758081053466625572864 : Int) * 1 * 3475769847460609006045089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2)) = N3.frac (3363758081053466625572864) (3475769847460609006045089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3287241218457034287510741752726712223082171527679132411088553890502014669809965044649597005798909754294631913990080060795322576697451298342167839241648800834287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3475769847460609006045089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3181305062829597465112917221733274138859356786914158704369779168652288706451180119134198584948581772605267018587537664584219334014360553927494423622379594842112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3363758081053466625572864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 3475769847460609006045089 * (3181305062829597465112917221733274138859356786914158704369779168652288706451180119134198584948581772605267018587537664584219334014360553927494423622379594842112 : Int) = (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 3287241218457034287510741752726712223082171527679132411088553890502014669809965044649597005798909754294631913990080060795322576697451298342167839241648800834287 * (3363758081053466625572864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))) = N3.frac (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625) (3181305062829597465112917221733274138859356786914158704369779168652288706451180119134198584948581772605267018587537664584219334014360553927494423622379594842112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3181305062829597465112917221733274138859356786914158704369779168652288706451180119134198584948581772605267018587537664584219334014360553927494423622379594842112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * (1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 : Int) = (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 1 * 3181305062829597465112917221733274138859356786914158704369779168652288706451180119134198584948581772605267018587537664584219334014360553927494423622379594842112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2)))) = N3.frac (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625) (1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G028082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G028082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G028082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G028082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((47801877387 : Int) * 1099511627776 - (764830038191 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (764830038191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (764830038191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (764830038191 : Int) = (1 : Int) * 1099511627776 * (764830038191 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) / q11EdgeS001G028082E2LogDown) = N3.frac (1) (764830038191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1258693619063549352490328647502200392995521368944286633570960988888980942660879647301171908506857647280883674211195383748097145149471960 : Int) * 1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 - (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671) * (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) = (-6350911256314376753373222232485339499361407381235590441769937568858874732296316900644602037537049781074110347632988676444982840917832981200643208814006467887035 : Int) * 3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 * 1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) = N3.frac (-6350911256314376753373222232485339499361407381235590441769937568858874732296316900644602037537049781074110347632988676444982840917832981200643208814006467887035) (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6350911256314376753373222232485339499361407381235590441769937568858874732296316900644602037537049781074110347632988676444982840917832981200643208814006467887035 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) * (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Int) = (-14594626540722820003978689403440084376527912526503143739606924313036046057708900424985064032146209195433463319121639189240119870941364193721136985624863825504610192938916534263 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogK : Rat) * L2.hi)) = N3.frac (-14594626540722820003978689403440084376527912526503143739606924313036046057708900424985064032146209195433463319121639189240119870941364193721136985624863825504610192938916534263) (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1258693619063549352490328647502200392995521368944286633570960988888980942660879647301171908506857647280883674211195383748097145149471960 : Int) * 1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 + (661018629294417789111693401113604611884457590692663903604496113226881146039049306000777084590110602344003304801978511915601303494832645911422119140625 : Int) * 3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671) * (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) = (-6350911241771966908896030872028084674862105919777523446531331689559960241304931687785517305519953920091677096064915970801455578774604304314324998762719846793285 : Int) * 3467783636426670844215654597158874870300479604781507128239198906146835890503112826311608590702294631045222596109149419348116950095039671 * 1590652531414798732556458610866637069429678393457079352184889584326144353225590059567099292474290886302633509293768832292109667007180276963747211811189797421056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) = N3.frac (-6350911241771966908896030872028084674862105919777523446531331689559960241304931687785517305519953920091677096064915970801455578774604304314324998762719846793285) (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764830038191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6350911241771966908896030872028084674862105919777523446531331689559960241304931687785517305519953920091677096064915970801455578774604304314324998762719846793285 : Int) * 764830038191 + (1 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) * (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) = (-6350911241749089698310856079460179987861484727456350759280410865227603268709005210693283209020436755749068704212122702555958213881198784534728517003332813783109 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 * 764830038191 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) / q11EdgeS001G028082E2LogDown)) = N3.frac (-6350911241749089698310856079460179987861484727456350759280410865227603268709005210693283209020436755749068704212122702555958213881198784534728517003332813783109) (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6350911241749089698310856079460179987861484727456350759280410865227603268709005210693283209020436755749068704212122702555958213881198784534728517003332813783109 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616) * (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Int) = (-14594626533777549916213300672095725415605592759877593613523083166429921556797483770013705730846362543099479979880944965174490596458113999659695037456666374772794645634836441097 : Int) * 17497177845562786058121044719533007763726462328027872874033785427587587885481490655238092217217199749328968602231457155213206337078983046601219329923087771631616 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) / q11EdgeS001G028082E2LogDown)) + ((q11EdgeS001G028082E2LogK : Rat) * L2.lo)) = N3.frac (-14594626533777549916213300672095725415605592759877593613523083166429921556797483770013705730846362543099479979880944965174490596458113999659695037456666374772794645634836441097) (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1923334030096 : Int) * 8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 ≤ (-14594626540722820003978689403440084376527912526503143739606924313036046057708900424985064032146209195433463319121639189240119870941364193721136985624863825504610192938916534263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1129276264681406340455465753473536535389040012480887011334913550885175131735702144443234873095297605224415818630631741143575902360849641132332096207834137370460074688393510912 rfl
  have hInt115 : (-14594626540722820003978689403440084376527912526503143739606924313036046057708900424985064032146209195433463319121639189240119870941364193721136985624863825504610192938916534263 : Int) * 1099511627776 < ((-1923334030096 : Int)+1) * 8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7214028295771429723940936948635327182513363975416925295085310365925617736631250110442482622449708073586165675811095494275319026132165193558343319748228070629539925311606489087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogK : Rat) * L2.hi))) = N3.frac (-1923334030096) 1099511627776 := root129_rdn_cert (-1923334030096 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1923334029180 : Int)-1) * 8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 < (-14594626533777549916213300672095725415605592759877593613523083166429921556797483770013705730846362543099479979880944965174490596458113999659695037456666374772794645634836441097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3410822993221353811590667242815015547128448887908841992336237597037022465689517443936375816337472424142070567131527573691038450816200887307726986322988665463891757914786889727 rfl
  have hInt119 : (-14594626533777549916213300672095725415605592759877593613523083166429921556797483770013705730846362543099479979880944965174490596458113999659695037456666374772794645634836441097 : Int) * 1099511627776 ≤ (-1923334029180 : Int) * 8343304560452836064396402702108863717902403987897812306420223916810792868366952254885717495545005678810581494441727235418894928493014834690675415956062208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932481567231482252805735459293848170773955099988970314083986319773770402677434810949341679207533254668510927310199661727856477676813947382948429633073542536108242085213110272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) / q11EdgeS001G028082E2LogDown)) + ((q11EdgeS001G028082E2LogK : Rat) * L2.lo))) = N3.frac (-1923334029180) 1099511627776 := root129_rup_cert (-1923334029180 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082E2LogPositive.lo = N3.frac (-120208376881) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G028082E2LogPositive.hi = N3.frac (-480833507295) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1923334030096 : Int) * 68719476736 = (-120208376881 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogK : Rat) * L2.hi))) = q11EdgeS001G028082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1923334029180 : Int) * 274877906944 = (-480833507295 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082E2LogY * q11EdgeS001G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E2LogY) * q11EdgeS001G028082E2LogP6) / ((1 : Rat) - (q11EdgeS001G028082E2LogY ^ 2))))) + ((q11EdgeS001G028082E2LogUp - q11EdgeS001G028082E2LogDown) / q11EdgeS001G028082E2LogDown)) + ((q11EdgeS001G028082E2LogK : Rat) * L2.lo))) = q11EdgeS001G028082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082E2LogValue : QI := ⟨((-120208376881 : Rat) / 68719476736), ((-480833507295 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082E2LogValue_exact : logI q11EdgeS001G028082E2LogArgument = q11EdgeS001G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082E2LogArgument q11EdgeS001G028082E2LogK q11EdgeS001G028082E2LogPositive q11EdgeS001G028082E2LogValue q11EdgeS001G028082E2LogK_exact q11EdgeS001G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2LogArgument = N3.frac (4371634281554327083101568341194038288024561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (4371634281554327083101568341194038288024561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4371634281554327083101568341194038288024560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082E2LogPositive.lo = N3.frac (-120208376881) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G028082E2LogPositive.hi = N3.frac (-480833507295) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G028082E2LogValue.lo = N3.frac (-120208376881) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G028082E2LogValue.hi = N3.frac (-480833507295) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-120208376881 : Int) * 68719476736 = (-120208376881 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G028082E2LogPositive.lo = q11EdgeS001G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-480833507295 : Int) * 274877906944 = (-480833507295 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G028082E2LogPositive.hi = q11EdgeS001G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082E2AtanMagnitude : Rat := ((2002268996508092389081 : Rat) / 602123863650000000000)
def q11EdgeS001G028082E2AtanReduced : Rat := ((602123863650000000000 : Rat) / 2002268996508092389081)
def q11EdgeS001G028082E2AtanRatio : Rat := ((406226458091907610919 : Rat) / 8611199849682369556324)
def q11EdgeS001G028082E2AtanDown : Rat := ((51868580683 : Rat) / 1099511627776)
def q11EdgeS001G028082E2AtanUp : Rat := ((12967145171 : Rat) / 274877906944)
def q11EdgeS001G028082E2AtanIndex : Nat := 1
theorem q11EdgeS001G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082E2AtanArgument = q11EdgeS001G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082E2AtanArgument = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (2002268996508092389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002268996508092389081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082E2AtanMagnitude = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2002268996508092389081 : Int) * 602123863650000000000 = (2002268996508092389081 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082E2AtanArgument = q11EdgeS001G028082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082E2AtanMagnitude = q11EdgeS001G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G028082E2AtanMagnitude = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (2002268996508092389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400145132858092389080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (2002268996508092389081 : Int) = (602123863650000000000 : Int) * 1 * (2002268996508092389081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082E2AtanMagnitude) = N3.frac (602123863650000000000) (2002268996508092389081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082E2AtanReduced = N3.frac (602123863650000000000) (2002268996508092389081) := rfl
  have hInt14 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 2002268996508092389081 = (602123863650000000000 : Int) * 2002268996508092389081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082E2AtanMagnitude) = q11EdgeS001G028082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082E2AtanIndex_exact : atIdx q11EdgeS001G028082E2AtanReduced = q11EdgeS001G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G028082E2AtanReduced = N3.frac (602123863650000000000) (2002268996508092389081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2002268996508092389081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002268996508092389080 rfl
  have hInt12 : (1 : Int) * 2002268996508092389081 ≤ (602123863650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2814721912691907610919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G028082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2002268996508092389081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002268996508092389080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (602123863650000000000 : Int) * 8 < (3 : Int) * 2002268996508092389081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189816080324277167242 rfl
  have hBridge25 : q11EdgeS001G028082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G028082E2AtanIndex]
theorem q11EdgeS001G028082E2AtanRatio_exact : (q11EdgeS001G028082E2AtanReduced - (q11EdgeS001G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082E2AtanReduced * ((q11EdgeS001G028082E2AtanIndex : Rat) / 4)) = q11EdgeS001G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G028082E2AtanReduced = N3.frac (602123863650000000000) (2002268996508092389081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G028082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G028082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G028082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8009075986032369556324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 4 - (1 : Int) * 2002268996508092389081) * (8009075986032369556324 : Int) = (406226458091907610919 : Int) * 2002268996508092389081 * 4 := rfl
  have hBridge16 : (q11EdgeS001G028082E2AtanReduced - ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (406226458091907610919) (8009075986032369556324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (1 : Int) * (2002268996508092389081 : Int) = (150530965912500000000 : Int) * 2002268996508092389081 * 4 := rfl
  have hBridge22 : (q11EdgeS001G028082E2AtanReduced * ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (150530965912500000000) (2002268996508092389081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2002268996508092389081 + (150530965912500000000 : Int) * 1) * (2002268996508092389081 : Int) = (2152799962420592389081 : Int) * 1 * 2002268996508092389081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082E2AtanReduced * ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2152799962420592389081) (2002268996508092389081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8009075986032369556324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2002268996508092389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8611199849682369556324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2152799962420592389081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (406226458091907610919 : Int) * 2002268996508092389081 * (8611199849682369556324 : Int) = (406226458091907610919 : Int) * 8009075986032369556324 * (2152799962420592389081 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082E2AtanReduced - ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082E2AtanReduced * ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (406226458091907610919) (8611199849682369556324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082E2AtanRatio = N3.frac (406226458091907610919) (8611199849682369556324) := rfl
  have hInt35 : (8611199849682369556324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8611199849682369556324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (406226458091907610919 : Int) * 8611199849682369556324 = (406226458091907610919 : Int) * 8611199849682369556324 := rfl
  have hBridge38 : ((q11EdgeS001G028082E2AtanReduced - ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082E2AtanReduced * ((q11EdgeS001G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082E2AtanDown_exact : rdn q11EdgeS001G028082E2AtanRatio = q11EdgeS001G028082E2AtanDown := by
  have hBridge1 : q11EdgeS001G028082E2AtanRatio = N3.frac (406226458091907610919) (8611199849682369556324) := rfl
  have hInt2 : 0 < (8611199849682369556324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51868580683 : Int) * 8611199849682369556324 ≤ (406226458091907610919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1624927039738654396852 rfl
  have hInt4 : (406226458091907610919 : Int) * 1099511627776 < ((51868580683 : Int)+1) * 8611199849682369556324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6986272809943715159471 rfl
  have hBridge5 : (rdn q11EdgeS001G028082E2AtanRatio) = N3.frac (51868580683) 1099511627776 := root129_rdn_cert (51868580683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51868580683 : Int) * 1099511627776 = (51868580683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082E2AtanRatio) = q11EdgeS001G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082E2AtanUp_exact : rup q11EdgeS001G028082E2AtanRatio = q11EdgeS001G028082E2AtanUp := by
  have hBridge1 : q11EdgeS001G028082E2AtanRatio = N3.frac (406226458091907610919) (8611199849682369556324) := rfl
  have hInt2 : 0 < (8611199849682369556324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51868580684 : Int)-1) * 8611199849682369556324 < (406226458091907610919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1624927039738654396851 rfl
  have hInt4 : (406226458091907610919 : Int) * 1099511627776 ≤ (51868580684 : Int) * 8611199849682369556324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6986272809943715159472 rfl
  have hBridge5 : (rup q11EdgeS001G028082E2AtanRatio) = N3.frac (51868580684) 1099511627776 := root129_rup_cert (51868580684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082E2AtanUp = N3.frac (12967145171) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51868580684 : Int) * 274877906944 = (12967145171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082E2AtanRatio) = q11EdgeS001G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082E2AtanH0 : Rat := ((8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G028082E2AtanH1 : Rat := ((2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G028082E2AtanH2 : Rat := ((1222482063111902044973017489215755484726817201603434415322773655588198284813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G028082E2AtanH3 : Rat := ((144438680734471027837220607581171169599686995426319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082E2AtanH4 : Rat := ((13273970868802300995049535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082E2AtanP1 : Rat := ((2690349662068880746489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082E2AtanP2 : Rat := ((7237981304194140830074722230672881885827121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082E2AtanP3 : Rat := ((19472700555799583519878246594990214782998988929847800163681728169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082E2AtanP4 : Rat := ((52388373359863915812885451519109091030604081655661184385424845783473922700890299148641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082E2AtanP5 : Rat := ((140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082E2AtanP6 : Rat := ((379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082E2AtanH6_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 6 0 = q11EdgeS001G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082E2AtanH5_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 5 1 = q11EdgeS001G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2690349662068880746489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH6)) = q11EdgeS001G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 5 0 q11EdgeS001G028082E2AtanH6 q11EdgeS001G028082E2AtanH5 q11EdgeS001G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8178178773d2f98c : q11EdgeS001G028082E2AtanH4 = N3.frac (13273970868802300995049535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanH4_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 4 2 = q11EdgeS001G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH4 = N3.frac (13273970868802300995049535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8178178773d2f98c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2690349662068880746489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2690349662068880746489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH5) = N3.frac (-2690349662068880746489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2690349662068880746489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273970868802300995049535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH5)) = N3.frac (13273970868802300995049535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273970868802300995049535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273970868802300995049535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH5)) = q11EdgeS001G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 4 1 q11EdgeS001G028082E2AtanH5 q11EdgeS001G028082E2AtanH4 q11EdgeS001G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bb3812e9d508d0c : q11EdgeS001G028082E2AtanH3 = N3.frac (144438680734471027837220607581171169599686995426319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanH3_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 3 3 = q11EdgeS001G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH3 = N3.frac (144438680734471027837220607581171169599686995426319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bb3812e9d508d0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH4 = N3.frac (13273970868802300995049535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8178178773d2f98c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2690349662068880746489 : Int) * (13273970868802300995049535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-35711623041194437849170122534407049464332332615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH4) = N3.frac (-35711623041194437849170122534407049464332332615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-35711623041194437849170122534407049464332332615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144438680734471027837220607581171169599686995426319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH4)) = N3.frac (144438680734471027837220607581171169599686995426319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144438680734471027837220607581171169599686995426319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144438680734471027837220607581171169599686995426319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH4)) = q11EdgeS001G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 3 2 q11EdgeS001G028082E2AtanH4 q11EdgeS001G028082E2AtanH3 q11EdgeS001G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7dddb5dc0799c2c : q11EdgeS001G028082E2AtanH2 = N3.frac (1222482063111902044973017489215755484726817201603434415322773655588198284813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanH2_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 2 4 = q11EdgeS001G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH2 = N3.frac (1222482063111902044973017489215755484726817201603434415322773655588198284813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7dddb5dc0799c2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH3 = N3.frac (144438680734471027837220607581171169599686995426319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bb3812e9d508d0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2690349662068880746489 : Int) * (144438680734471027837220607581171169599686995426319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-388590555903659085641535759817409348325827786273904531099888381517443991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH3) = N3.frac (-388590555903659085641535759817409348325827786273904531099888381517443991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-388590555903659085641535759817409348325827786273904531099888381517443991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222482063111902044973017489215755484726817201603434415322773655588198284813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH3)) = N3.frac (1222482063111902044973017489215755484726817201603434415322773655588198284813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222482063111902044973017489215755484726817201603434415322773655588198284813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222482063111902044973017489215755484726817201603434415322773655588198284813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH3)) = q11EdgeS001G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 2 3 q11EdgeS001G028082E2AtanH3 q11EdgeS001G028082E2AtanH2 q11EdgeS001G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_71ec06a64429b6d0 : q11EdgeS001G028082E2AtanH1 = N3.frac (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanH1_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 1 5 = q11EdgeS001G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH1 = N3.frac (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71ec06a64429b6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH2 = N3.frac (1222482063111902044973017489215755484726817201603434415322773655588198284813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7dddb5dc0799c2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2690349662068880746489 : Int) * (1222482063111902044973017489215755484726817201603434415322773655588198284813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3288904205378373811946827024430083507929472565637664844386282295487799576014532767442468871771557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH2) = N3.frac (-3288904205378373811946827024430083507929472565637664844386282295487799576014532767442468871771557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3288904205378373811946827024430083507929472565637664844386282295487799576014532767442468871771557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH2)) = N3.frac (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH2)) = q11EdgeS001G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 1 4 q11EdgeS001G028082E2AtanH2 q11EdgeS001G028082E2AtanH1 q11EdgeS001G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b4d3dba0102a5ab : q11EdgeS001G028082E2AtanH0 = N3.frac (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanH0_exact : hsum (-q11EdgeS001G028082E2AtanDown ^ 2) 0 6 = q11EdgeS001G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge8 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (-2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E2AtanH0 = N3.frac (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b4d3dba0102a5ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E2AtanH1 = N3.frac (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71ec06a64429b6d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2690349662068880746489 : Int) * (2463776122283272771354303243601402608858194250756296284444446774739175983700625302509078741539973723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6628419257998180307151498589277429394389299732918129457163634979085922818402157661823987711766360453578885709473684508547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH1) = N3.frac (-6628419257998180307151498589277429394389299732918129457163634979085922818402157661823987711766360453578885709473684508547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6628419257998180307151498589277429394389299732918129457163634979085922818402157661823987711766360453578885709473684508547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH1)) = N3.frac (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082E2AtanDown ^ 2)) * q11EdgeS001G028082E2AtanH1)) = q11EdgeS001G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E2AtanDown ^ 2) 0 5 q11EdgeS001G028082E2AtanH1 q11EdgeS001G028082E2AtanH0 q11EdgeS001G028082E2AtanH1_exact hBridge33
theorem q11EdgeS001G028082E2AtanP0_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ffa8aa45a5ff5ff : q11EdgeS001G028082E2AtanP1 = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP1_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP1 = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ffa8aa45a5ff5ff
  have hBridge2 : q11EdgeS001G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP0 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2690349662068880746489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2690349662068880746489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP0 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 0 q11EdgeS001G028082E2AtanP0 q11EdgeS001G028082E2AtanP1 q11EdgeS001G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_140c2834f7da3940 : q11EdgeS001G028082E2AtanP2 = N3.frac (7237981304194140830074722230672881885827121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP2_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP2 = N3.frac (7237981304194140830074722230672881885827121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_140c2834f7da3940
  have hBridge2 : q11EdgeS001G028082E2AtanP1 = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ffa8aa45a5ff5ff
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2690349662068880746489 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7237981304194140830074722230672881885827121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP1 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (7237981304194140830074722230672881885827121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7237981304194140830074722230672881885827121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7237981304194140830074722230672881885827121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP1 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 1 q11EdgeS001G028082E2AtanP1 q11EdgeS001G028082E2AtanP2 q11EdgeS001G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d08d94d9d7b24cef : q11EdgeS001G028082E2AtanP3 = N3.frac (19472700555799583519878246594990214782998988929847800163681728169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP3_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP3 = N3.frac (19472700555799583519878246594990214782998988929847800163681728169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d08d94d9d7b24cef
  have hBridge2 : q11EdgeS001G028082E2AtanP2 = N3.frac (7237981304194140830074722230672881885827121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_140c2834f7da3940
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7237981304194140830074722230672881885827121 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19472700555799583519878246594990214782998988929847800163681728169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP2 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (19472700555799583519878246594990214782998988929847800163681728169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19472700555799583519878246594990214782998988929847800163681728169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19472700555799583519878246594990214782998988929847800163681728169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP2 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 2 q11EdgeS001G028082E2AtanP2 q11EdgeS001G028082E2AtanP3 q11EdgeS001G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_811f135dd8172ae7 : q11EdgeS001G028082E2AtanP4 = N3.frac (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP4_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP4 = N3.frac (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811f135dd8172ae7
  have hBridge2 : q11EdgeS001G028082E2AtanP3 = N3.frac (19472700555799583519878246594990214782998988929847800163681728169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d08d94d9d7b24cef
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19472700555799583519878246594990214782998988929847800163681728169 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP3 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP3 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 3 q11EdgeS001G028082E2AtanP3 q11EdgeS001G028082E2AtanP4 q11EdgeS001G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2320c782ef35d4a1 : q11EdgeS001G028082E2AtanP5 = N3.frac (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP5_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP5 = N3.frac (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2320c782ef35d4a1
  have hBridge2 : q11EdgeS001G028082E2AtanP4 = N3.frac (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811f135dd8172ae7
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52388373359863915812885451519109091030604081655661184385424845783473922700890299148641 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP4 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP4 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 4 q11EdgeS001G028082E2AtanP4 q11EdgeS001G028082E2AtanP5 q11EdgeS001G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_767cf75a746724e5 : q11EdgeS001G028082E2AtanP6 = N3.frac (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanP6_exact : (q11EdgeS001G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G028082E2AtanP6 = N3.frac (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_767cf75a746724e5
  have hBridge2 : q11EdgeS001G028082E2AtanP5 = N3.frac (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2320c782ef35d4a1
  have hBridge3 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51868580683 : Int) * (51868580683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2690349662068880746489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E2AtanDown ^ 2) = (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanDown) := pow_two q11EdgeS001G028082E2AtanDown
  have hBridge10 : (q11EdgeS001G028082E2AtanDown ^ 2) = N3.frac (2690349662068880746489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140943042565048240537564697291798730740996975976542731286899665013301127193127731268927608979598913249871449 : Int) * (2690349662068880746489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E2AtanP5 * (q11EdgeS001G028082E2AtanDown ^ 2)) = N3.frac (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E2AtanP5 * (q11EdgeS001G028082E2AtanDown ^ 2)) = q11EdgeS001G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E2AtanDown ^ 2) 5 q11EdgeS001G028082E2AtanP5 q11EdgeS001G028082E2AtanP6 q11EdgeS001G028082E2AtanP5_exact hBridge19
def q11EdgeS001G028082E2AtanSeries : QI := ⟨((7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477 : Rat) / (45045 * 2 ^ 520)), ((7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G028082E2AtanShifted : QI := ⟨((4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G028082E2AtanPositive : QI := ⟨((18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G028082E2AtanValue : QI := ⟨((1405921781737 : Rat) / 1099511627776), ((1405921781739 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1bbca04a5cf11731 : q11EdgeS001G028082E2AtanSeries.lo = N3.frac (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cd36da1366182a9 : q11EdgeS001G028082E2AtanSeries.hi = N3.frac (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanSeries_exact : atser q11EdgeS001G028082E2AtanRatio = q11EdgeS001G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082E2AtanRatio q11EdgeS001G028082E2AtanDown q11EdgeS001G028082E2AtanUp q11EdgeS001G028082E2AtanH0 q11EdgeS001G028082E2AtanP6 q11EdgeS001G028082E2AtanSeries
    q11EdgeS001G028082E2AtanDown_exact q11EdgeS001G028082E2AtanUp_exact q11EdgeS001G028082E2AtanH0_exact q11EdgeS001G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2AtanDown = N3.frac (51868580683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082E2AtanUp = N3.frac (12967145171) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G028082E2AtanH0 = N3.frac (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b4d3dba0102a5ab
  have hBridge7 : q11EdgeS001G028082E2AtanP6 = N3.frac (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_767cf75a746724e5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51868580683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51868580683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51868580683 : Int) * (8940867408313140082850608432401158715158041272420341342501071035434258087469952581729897161403911225471825605176096380039293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (463750102544095211316418088111639652239863478834778457613917340015336167552180506823641322629571442950154791145381657511052299680777119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) = N3.frac (463750102544095211316418088111639652239863478834778457613917340015336167552180506823641322629571442950154791145381657511052299680777119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51868580683 : Int) * (379186066935837408928243305810646517616662637092496440867623201880896497600810418297393999321262822074375647077064536390408092561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) = N3.frac (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat)) = N3.frac (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((463750102544095211316418088111639652239863478834778457613917340015336167552180506823641322629571442950154791145381657511052299680777119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) - ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat))) = N3.frac (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((463750102544095211316418088111639652239863478834778457613917340015336167552180506823641322629571442950154791145381657511052299680777119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19667843106730921229164252464894161619392846857223700177032652569202077342179751107645360142434967924213026677267055024563871736296360599163 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7288313146588352254915463333339036016331401686057155452482832412048802839220870527572772182889590629757078037193948021019541049209215689555354409676637670330067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) + ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat))) = N3.frac (7288313146588352254915463333339036016331401686057155452482832412048802839220870527572772182889590629757078037193948021019541049209215689555354409676637670330067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12967145171 : Int) * 1099511627776 - (51868580683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082E2AtanUp - q11EdgeS001G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7288313146588352254915463333339036016331401686057155452482832412048802839220870527572772182889590629757078037193948021019541049209215689555354409676637670330067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) + ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G028082E2AtanUp - q11EdgeS001G028082E2AtanDown)) = N3.frac (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082E2AtanSeries.lo = N3.frac (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bbca04a5cf11731
  have hBridge52 : q11EdgeS001G028082E2AtanSeries.hi = N3.frac (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd36da1366182a9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) - ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat))) = q11EdgeS001G028082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanH0) + ((q11EdgeS001G028082E2AtanDown * q11EdgeS001G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G028082E2AtanUp - q11EdgeS001G028082E2AtanDown)) = q11EdgeS001G028082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4cde3832df4f977d : q11EdgeS001G028082E2AtanShifted.lo = N3.frac (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a84449b485a79fa7 : q11EdgeS001G028082E2AtanShifted.hi = N3.frac (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanShifted_exact : atanS q11EdgeS001G028082E2AtanReduced = q11EdgeS001G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082E2AtanReduced q11EdgeS001G028082E2AtanRatio q11EdgeS001G028082E2AtanIndex q11EdgeS001G028082E2AtanSeries q11EdgeS001G028082E2AtanShifted
    q11EdgeS001G028082E2AtanIndex_exact q11EdgeS001G028082E2AtanRatio_exact q11EdgeS001G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G028082E2AtanSeries.lo = N3.frac (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bbca04a5cf11731
  have hBridge9 : q11EdgeS001G028082E2AtanSeries.hi = N3.frac (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd36da1366182a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7288313146588352118617310603693751898223132104340615430090403691488560612384588223002376201583915453774732250119620306223266175748524369327723277142858718130477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G028082E2AtanSeries.lo) = N3.frac (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7288313146728971418364447203401620063547434862299601055819176037539253564467195397547908525247909818169573033034842425131904810537541143619827950488259511307987 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G028082E2AtanSeries.hi) = N3.frac (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G028082E2AtanShifted.lo = N3.frac (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cde3832df4f977d
  have hBridge21 : q11EdgeS001G028082E2AtanShifted.hi = N3.frac (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84449b485a79fa7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G028082E2AtanSeries.lo) = q11EdgeS001G028082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G028082E2AtanSeries.hi) = q11EdgeS001G028082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G028082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f8b6f03fb8d6e23c : q11EdgeS001G028082E2AtanPositive.lo = N3.frac (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4aebc4f9dbaa32f : q11EdgeS001G028082E2AtanPositive.hi = N3.frac (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E2AtanPositive_exact : atanP q11EdgeS001G028082E2AtanMagnitude = q11EdgeS001G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082E2AtanMagnitude q11EdgeS001G028082E2AtanReduced q11EdgeS001G028082E2AtanShifted q11EdgeS001G028082E2AtanPositive
    q11EdgeS001G028082E2AtanReduced_exact q11EdgeS001G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2AtanMagnitude = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (2002268996508092389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400145132858092389080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082E2AtanShifted.lo = N3.frac (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cde3832df4f977d
  have hBridge24 : q11EdgeS001G028082E2AtanShifted.hi = N3.frac (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84449b485a79fa7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4307275152208643642272306191911479404987037519077273508857190429047851114683647185572162904474636243125454130269691129922878318096800265427612438538856957911320127373553629283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082E2AtanShifted.hi) = N3.frac (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4307275152195233140786828609904218941278573613794908951285715012945856777196542695190488603674299235482450525196828758541348419726472694556031662963710470732703851862348597149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082E2AtanShifted.lo) = N3.frac (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082E2AtanPositive.lo = N3.frac (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8b6f03fb8d6e23c
  have hBridge46 : q11EdgeS001G028082E2AtanPositive.hi = N3.frac (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4aebc4f9dbaa32f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082E2AtanShifted.hi) = q11EdgeS001G028082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082E2AtanShifted.lo) = q11EdgeS001G028082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082E2AtanValue_exact : atanI q11EdgeS001G028082E2AtanArgument = q11EdgeS001G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082E2AtanArgument q11EdgeS001G028082E2AtanMagnitude q11EdgeS001G028082E2AtanPositive q11EdgeS001G028082E2AtanValue
    q11EdgeS001G028082E2AtanMagnitude_exact q11EdgeS001G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2AtanArgument = N3.frac (2002268996508092389081) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (2002268996508092389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002268996508092389081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082E2AtanPositive.lo = N3.frac (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8b6f03fb8d6e23c
  have hBridge10 : q11EdgeS001G028082E2AtanPositive.hi = N3.frac (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4aebc4f9dbaa32f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1405921781737 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3859224144457580848115198670985448185234206908616296777222176351719055725713439848277212741826961382432815013171751351552268803211243048183983030061686390472957197164899991552 rfl
  have hInt13 : (18854097826251853287700662435953919051942395294854653049030591897624766039501054467036443043225251108361222695728161964487350897362931829979491333439757986232164792358592382877 : Int) * 1099511627776 < ((1405921781737 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10885763848810590205359214318374472195925657187784688567005309615869978960191416684194477389055073893453354055480842988308750328899697704824735322464657801527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G028082E2AtanPositive.lo) = N3.frac (1405921781737) 1099511627776 := root129_rdn_cert (1405921781737 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1405921781739 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3859238549840760762279580009607532641114903546992514334829339129720390575682318837589593901285248100265708449971808477856746266774050443861017696740592371613317128443444330495 rfl
  have hInt17 : (18854097826265263789259864957927520370918231265083817208507866634208765303709296387256062517455112398666584751455434512248311641076522372550377204675459177175824659632429135971 : Int) * 1099511627776 ≤ (1405921781739 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10885749443427410291194832979752387740044960549408471009398146837868644110222537694882096229596787175620460618680785862004272865336890309147700655785751820386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G028082E2AtanPositive.hi) = N3.frac (1405921781739) 1099511627776 := root129_rup_cert (1405921781739 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082E2AtanValue.lo = N3.frac (1405921781737) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G028082E2AtanValue.hi = N3.frac (1405921781739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1405921781737 : Int) * 1099511627776 = (1405921781737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082E2AtanPositive.lo) = q11EdgeS001G028082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1405921781739 : Int) * 1099511627776 = (1405921781739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082E2AtanPositive.hi) = q11EdgeS001G028082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082E2 : EV := ⟨⟨((-654289623545 : Rat) / 1099511627776), ((-654289623361 : Rat) / 1099511627776)⟩, ⟨((-120208376881 : Rat) / 137438953472), ((-480833507295 : Rat) / 549755813888)⟩, ⟨((1405921781737 : Rat) / 1099511627776), ((1405921781739 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G028082E2AtU_exact : edge q11EdgeS001G028082E2U q11EdgeS001G028082Y = q11EdgeS001G028082E2 := by
  refine q11Edge082_exact q11EdgeS001G028082E2U q11EdgeS001G028082Y q11EdgeS001G028082E2LogArgument q11EdgeS001G028082E2AtanArgument q11EdgeS001G028082E2LogValue q11EdgeS001G028082E2AtanValue q11EdgeS001G028082E2
    q11EdgeS001G028082E2LogArgument_exact q11EdgeS001G028082E2AtanArgument_exact q11EdgeS001G028082E2LogValue_exact q11EdgeS001G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E2U = N3.frac (2002268996508092389081) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (2002268996508092389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002268996508092389081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082E2LogValue.lo = N3.frac (-120208376881) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G028082E2LogValue.hi = N3.frac (-480833507295) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-120208376881 : Int) * (137438953472 : Int) = (-120208376881 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) = N3.frac (-120208376881) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-480833507295 : Int) * (549755813888 : Int) = (-480833507295 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) = N3.frac (-480833507295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082E2AtanValue.lo = N3.frac (1405921781737) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G028082E2AtanValue.hi = N3.frac (1405921781739) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-120208376881 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-257647330353 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-257647330353) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2002268996508092389081 : Int) * (-257647330353 : Int) * (689095147792331950360719523840000 : Int) = (-515879261598890283207397417075593 : Int) * 5013827087476470845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (-515879261598890283207397417075593) (689095147792331950360719523840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (1405921781737 : Int) * (8613689347404149379508994048 : Int) = (1322717273764335075250078125 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.lo) = N3.frac (1322717273764335075250078125) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689095147792331950360719523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-515879261598890283207397417075593 : Int) * 8613689347404149379508994048 + (1322717273764335075250078125 : Int) * 689095147792331950360719523840000) * (689095147792331950360719523840000 : Int) = (-410061879697743477187391167075593 : Int) * 689095147792331950360719523840000 * 8613689347404149379508994048 := rfl
  have hBridge57 : ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.lo)) = N3.frac (-410061879697743477187391167075593) (689095147792331950360719523840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-480833507295 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1030589321183 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1030589321183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2002268996508092389081 : Int) * (-1030589321183 : Int) * (2756380591169327801442878095360000 : Int) = (-2063517045937041532629236511202823 : Int) * 5013827087476470845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2063517045937041532629236511202823) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (1405921781739 : Int) * (8613689347404149379508994048 : Int) = (1322717273766216712323984375 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.hi) = N3.frac (1322717273766216712323984375) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2063517045937041532629236511202823 : Int) * 8613689347404149379508994048 + (1322717273766216712323984375 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (-1640247518331852184685561511202823 : Int) * 2756380591169327801442878095360000 * 8613689347404149379508994048 := rfl
  have hBridge77 : ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.hi)) = N3.frac (-1640247518331852184685561511202823) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689095147792331950360719523840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-654289623545 : Int) * 689095147792331950360719523840000 ≤ (-410061879697743477187391167075593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378792162796019914475615742328832 rfl
  have hInt80 : (-410061879697743477187391167075593 : Int) * 1099511627776 < ((-654289623545 : Int)+1) * 689095147792331950360719523840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310302984996312035885103781511167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.lo))) = N3.frac (-654289623545) 1099511627776 := root129_rdn_cert (-654289623545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-654289623361 : Int)-1) * 2756380591169327801442878095360000 < (-1640247518331852184685561511202823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907194640132713263183943383908351 rfl
  have hInt84 : (-1640247518331852184685561511202823 : Int) * 1099511627776 ≤ (-654289623361 : Int) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 849185951036614538258934711451648 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.hi))) = N3.frac (-654289623361) 1099511627776 := root129_rup_cert (-654289623361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082E2.g.lo = N3.frac (-654289623545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-654289623545 : Int) * 1099511627776 = (-654289623545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.lo))) = q11EdgeS001G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082E2.g.hi = N3.frac (-654289623361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-654289623361 : Int) * 1099511627776 = (-654289623361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E2AtanValue.hi))) = q11EdgeS001G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082E2.l.lo = N3.frac (-120208376881) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-120208376881 : Int) * 137438953472 = (-120208376881 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.lo) = q11EdgeS001G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082E2.l.hi = N3.frac (-480833507295) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-480833507295 : Int) * 549755813888 = (-480833507295 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E2LogValue.hi) = q11EdgeS001G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082E2.a.lo = N3.frac (1405921781737) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1405921781737 : Int) * 1099511627776 = (1405921781737 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G028082E2AtanValue.lo = q11EdgeS001G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082E2.a.hi = N3.frac (1405921781739) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1405921781739 : Int) * 1099511627776 = (1405921781739 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G028082E2AtanValue.hi = q11EdgeS001G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082E2_exact : edge (q11EdgeS001G028082X - 2) q11EdgeS001G028082Y = q11EdgeS001G028082E2 := by
  rw [q11EdgeS001G028082E2U_exact]
  exact q11EdgeS001G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
