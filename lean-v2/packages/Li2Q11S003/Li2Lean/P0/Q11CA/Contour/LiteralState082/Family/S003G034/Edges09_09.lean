/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082F00U : Rat := ((3653194808731330952829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082F00LogArgument : Rat := ((13724275694146365104244661386229773023103241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082F00AtanArgument : Rat := ((3653194808731330952829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082F00U_exact : q11EdgeS003G034082X + frequencyEdge 0 = q11EdgeS003G034082F00U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 2 + (1 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (3653194808731330952829 : Int) * 1307732443485794605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G034082X + frequencyEdge 0) = N3.frac (3653194808731330952829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082F00U = N3.frac (3653194808731330952829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3653194808731330952829 : Int) * 1307732443485794605000 = (3653194808731330952829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X + frequencyEdge 0) = q11EdgeS003G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082F00LogArgument_exact : q11EdgeS003G034082F00U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082F00LogArgument := by
  have hBridge1 : q11EdgeS003G034082F00U = N3.frac (3653194808731330952829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3653194808731330952829 : Int) * (3653194808731330952829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (13345832310541545744144036386229773023103241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082F00U * q11EdgeS003G034082F00U) = N3.frac (13345832310541545744144036386229773023103241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00U ^ 2) = (q11EdgeS003G034082F00U * q11EdgeS003G034082F00U) := pow_two q11EdgeS003G034082F00U
  have hBridge8 : (q11EdgeS003G034082F00U ^ 2) = N3.frac (13345832310541545744144036386229773023103241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13345832310541545744144036386229773023103241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082F00U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082F00LogArgument = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 = (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082F00U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082F00AtanArgument_exact : q11EdgeS003G034082F00U / q11EdgeS003G034082Y = q11EdgeS003G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G034082F00U = N3.frac (3653194808731330952829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3653194808731330952829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (3653194808731330952829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082F00U / q11EdgeS003G034082Y) = N3.frac (3653194808731330952829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082F00AtanArgument = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653194808731330952829 : Int) * 615177522025000000000 = (3653194808731330952829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082F00U / q11EdgeS003G034082Y) = q11EdgeS003G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082F00LogK : Int := 3
def q11EdgeS003G034082F00LogDown : Rat := ((1102964353137 : Rat) / 1099511627776)
def q11EdgeS003G034082F00LogUp : Rat := ((551482176569 : Rat) / 549755813888)
def q11EdgeS003G034082F00LogY : Rat := ((3452725361 : Rat) / 2202475980913)
theorem q11EdgeS003G034082F00LogK_exact : logRed q11EdgeS003G034082F00LogArgument = q11EdgeS003G034082F00LogK := by
  have hBridge1 : q11EdgeS003G034082F00LogArgument = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (789191815558937895414730894954248112530361 : Int) * 13724275694146365104244661386229773023103241 + (-6333360509228234976847992217535075267977002 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082F00LogArgument.num = (13724275694146365104244661386229773023103241 : Int) ∧ q11EdgeS003G034082F00LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (789191815558937895414730894954248112530361) (-6333360509228234976847992217535075267977002) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13724275694146365104244661386229773023103241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13724275694146365104244661386229773023103241 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13724275694146365104244661386229773023103241 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13681313149962615843373891425976848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13724275694146365104244661386229773023103241 : Int) * 1 * (13681313149962615843373891425976848200000000 : Int) = (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082F00LogArgument / pow2z (3 : Int)) = N3.frac (13724275694146365104244661386229773023103241) (13681313149962615843373891425976848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13681313149962615843373891425976848200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13681313149962615843373891425976848199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13724275694146365104244661386229773023103241 : Int) * 3 ≤ (4 : Int) * 13681313149962615843373891425976848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13552425517411368060761581545218073730690277 rfl
  have hBridge42 : (q11EdgeS003G034082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13681313149962615843373891425976848200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13681313149962615843373891425976848199999999 rfl
  have hInt45 : (2 : Int) * 13681313149962615843373891425976848200000000 ≤ (13724275694146365104244661386229773023103241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13810200782513863625986201306735622669309723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13724275694146365104244661386229773023103241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G034082F00LogDown_exact : rdn (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK) = q11EdgeS003G034082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogArgument = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13681313149962615843373891425976848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13724275694146365104244661386229773023103241 : Int) * 1 * (13681313149962615843373891425976848200000000 : Int) = (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK) = N3.frac (13724275694146365104244661386229773023103241) (13681313149962615843373891425976848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13681313149962615843373891425976848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1102964353137 : Int) * 13681313149962615843373891425976848200000000 ≤ (13724275694146365104244661386229773023103241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4213751142339703444405474936214163411222016 rfl
  have hInt18 : (13724275694146365104244661386229773023103241 : Int) * 1099511627776 < ((1102964353137 : Int)+1) * 13681313149962615843373891425976848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9467562007622912398968416489762684788777983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK)) = N3.frac (1102964353137) 1099511627776 := root129_rdn_cert (1102964353137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F00LogDown = N3.frac (1102964353137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1102964353137 : Int) * 1099511627776 = (1102964353137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK)) = q11EdgeS003G034082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F00LogUp_exact : rup (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK) = q11EdgeS003G034082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogArgument = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13681313149962615843373891425976848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13724275694146365104244661386229773023103241 : Int) * 1 * (13681313149962615843373891425976848200000000 : Int) = (13724275694146365104244661386229773023103241 : Int) * 1710164143745326980421736428247106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK) = N3.frac (13724275694146365104244661386229773023103241) (13681313149962615843373891425976848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13681313149962615843373891425976848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1102964353138 : Int)-1) * 13681313149962615843373891425976848200000000 < (13724275694146365104244661386229773023103241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4213751142339703444405474936214163411222015 rfl
  have hInt18 : (13724275694146365104244661386229773023103241 : Int) * 1099511627776 ≤ (1102964353138 : Int) * 13681313149962615843373891425976848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9467562007622912398968416489762684788777984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK)) = N3.frac (1102964353138) 1099511627776 := root129_rup_cert (1102964353138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F00LogUp = N3.frac (551482176569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1102964353138 : Int) * 549755813888 = (551482176569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082F00LogArgument / pow2z q11EdgeS003G034082F00LogK)) = q11EdgeS003G034082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F00LogY_exact : logCoordinate q11EdgeS003G034082F00LogDown = q11EdgeS003G034082F00LogY := by
  have hBridge1 : q11EdgeS003G034082F00LogDown = N3.frac (1102964353137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1102964353137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (3452725361 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082F00LogDown - (1 : Rat)) = N3.frac (3452725361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1102964353137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2202475980913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082F00LogDown + (1 : Rat)) = N3.frac (2202475980913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3452725361 : Int) * 1099511627776 * (2202475980913 : Int) = (3452725361 : Int) * 1099511627776 * (2202475980913 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082F00LogDown - (1 : Rat)) / (q11EdgeS003G034082F00LogDown + (1 : Rat))) = N3.frac (3452725361) (2202475980913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082F00LogDown = ((q11EdgeS003G034082F00LogDown - (1 : Rat)) / (q11EdgeS003G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082F00LogDown = N3.frac (3452725361) (2202475980913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt23 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3452725361 : Int) * 2202475980913 = (3452725361 : Int) * 2202475980913 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082F00LogDown = q11EdgeS003G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082F00LogH0 : Rat := ((9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332 : Rat) / 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785)
def q11EdgeS003G034082F00LogH1 : Rat := ((639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307 : Rat) / 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265)
def q11EdgeS003G034082F00LogH2 : Rat := ((79104480445214439848816721806261501487201185554668319369010890928602298319712 : Rat) / 395521707929810949677369811839952352861506484813322387588720937993792338566185)
def q11EdgeS003G034082F00LogH3 : Rat := ((2329596731891902595542881937109362150085375721454895 : Rat) / 16307145953295887794718553067049271788405475943808373)
def q11EdgeS003G034082F00LogH4 : Rat := ((53360012203297263376672148 : Rat) / 480239144203369472491043331)
def q11EdgeS003G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F00LogP1 : Rat := ((11921312418492580321 : Rat) / 4850900446498681540313569)
def q11EdgeS003G034082F00LogP2 : Rat := ((142117689779305414519442087728636463041 : Rat) / 23531235141841107928886800962553061743730845517761)
def q11EdgeS003G034082F00LogP3 : Rat := ((1694229380053509694776531143112264125372553252995040416161 : Rat) / 114147679056222496299385227082237331273162044679169520227625090330098799009)
def q11EdgeS003G034082F00LogP4 : Rat := ((20197437748206890680697239253977605219640463973208867531541908406898558967681 : Rat) / 553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121)
def q11EdgeS003G034082F00LogP5 : Rat := ((240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601 : Rat) / 2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849)
def q11EdgeS003G034082F00LogP6 : Rat := ((2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921 : Rat) / 13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081)
theorem q11EdgeS003G034082F00LogH6_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 6 0 = q11EdgeS003G034082F00LogH6 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082F00LogH5_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 5 1 = q11EdgeS003G034082F00LogH5 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4850900446498681540313569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH6)) = q11EdgeS003G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 5 0 q11EdgeS003G034082F00LogH6 q11EdgeS003G034082F00LogH5 q11EdgeS003G034082F00LogH6_exact hBridge32
theorem q11EdgeS003G034082F00LogH4_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 4 2 = q11EdgeS003G034082F00LogH4 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH4 = N3.frac (53360012203297263376672148) (480239144203369472491043331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53359904911485496943449259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (1 : Int) * (53359904911485496943449259 : Int) = (11921312418492580321 : Int) * 4850900446498681540313569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH5) = N3.frac (11921312418492580321) (53359904911485496943449259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53359904911485496943449259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480239144203369472491043331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53359904911485496943449259 + (11921312418492580321 : Int) * 9) * (480239144203369472491043331 : Int) = (53360012203297263376672148 : Int) * 9 * 53359904911485496943449259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH5)) = N3.frac (53360012203297263376672148) (480239144203369472491043331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480239144203369472491043331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480239144203369472491043331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53360012203297263376672148 : Int) * 480239144203369472491043331 = (53360012203297263376672148 : Int) * 480239144203369472491043331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH5)) = q11EdgeS003G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 4 1 q11EdgeS003G034082F00LogH5 q11EdgeS003G034082F00LogH4 q11EdgeS003G034082F00LogH5_exact hBridge32
theorem q11EdgeS003G034082F00LogH3_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 3 3 = q11EdgeS003G034082F00LogH3 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH3 = N3.frac (2329596731891902595542881937109362150085375721454895) (16307145953295887794718553067049271788405475943808373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH4 = N3.frac (53360012203297263376672148) (480239144203369472491043331) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480239144203369472491043331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2329592279042269684959793295292753112629353706258339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (53360012203297263376672148 : Int) * (2329592279042269684959793295292753112629353706258339 : Int) = (636121376130083298377402372719636574573599508 : Int) * 4850900446498681540313569 * 480239144203369472491043331 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH4) = N3.frac (636121376130083298377402372719636574573599508) (2329592279042269684959793295292753112629353706258339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2329592279042269684959793295292753112629353706258339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16307145953295887794718553067049271788405475943808373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2329592279042269684959793295292753112629353706258339 + (636121376130083298377402372719636574573599508 : Int) * 7) * (16307145953295887794718553067049271788405475943808373 : Int) = (2329596731891902595542881937109362150085375721454895 : Int) * 7 * 2329592279042269684959793295292753112629353706258339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH4)) = N3.frac (2329596731891902595542881937109362150085375721454895) (16307145953295887794718553067049271788405475943808373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16307145953295887794718553067049271788405475943808373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16307145953295887794718553067049271788405475943808373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2329596731891902595542881937109362150085375721454895 : Int) * 16307145953295887794718553067049271788405475943808373 = (2329596731891902595542881937109362150085375721454895 : Int) * 16307145953295887794718553067049271788405475943808373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH4)) = q11EdgeS003G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 3 2 q11EdgeS003G034082F00LogH4 q11EdgeS003G034082F00LogH3 q11EdgeS003G034082F00LogH4_exact hBridge32
theorem q11EdgeS003G034082F00LogH2_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 2 4 = q11EdgeS003G034082F00LogH2 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH2 = N3.frac (79104480445214439848816721806261501487201185554668319369010890928602298319712) (395521707929810949677369811839952352861506484813322387588720937993792338566185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH3 = N3.frac (2329596731891902595542881937109362150085375721454895) (16307145953295887794718553067049271788405475943808373) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16307145953295887794718553067049271788405475943808373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79104341585962189935473962367990470572301296962664477517744187598758467713237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (2329596731891902595542881937109362150085375721454895 : Int) * (79104341585962189935473962367990470572301296962664477517744187598758467713237 : Int) = (27771850449982668551887654206182979977718400768370253340665968766121295 : Int) * 4850900446498681540313569 * 16307145953295887794718553067049271788405475943808373 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH3) = N3.frac (27771850449982668551887654206182979977718400768370253340665968766121295) (79104341585962189935473962367990470572301296962664477517744187598758467713237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79104341585962189935473962367990470572301296962664477517744187598758467713237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395521707929810949677369811839952352861506484813322387588720937993792338566185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79104341585962189935473962367990470572301296962664477517744187598758467713237 + (27771850449982668551887654206182979977718400768370253340665968766121295 : Int) * 5) * (395521707929810949677369811839952352861506484813322387588720937993792338566185 : Int) = (79104480445214439848816721806261501487201185554668319369010890928602298319712 : Int) * 5 * 79104341585962189935473962367990470572301296962664477517744187598758467713237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH3)) = N3.frac (79104480445214439848816721806261501487201185554668319369010890928602298319712) (395521707929810949677369811839952352861506484813322387588720937993792338566185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395521707929810949677369811839952352861506484813322387588720937993792338566185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395521707929810949677369811839952352861506484813322387588720937993792338566185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79104480445214439848816721806261501487201185554668319369010890928602298319712 : Int) * 395521707929810949677369811839952352861506484813322387588720937993792338566185 = (79104480445214439848816721806261501487201185554668319369010890928602298319712 : Int) * 395521707929810949677369811839952352861506484813322387588720937993792338566185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH3)) = q11EdgeS003G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 2 3 q11EdgeS003G034082F00LogH3 q11EdgeS003G034082F00LogH2 q11EdgeS003G034082F00LogH3_exact hBridge32
theorem q11EdgeS003G034082F00LogH1_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 1 5 = q11EdgeS003G034082F00LogH1 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH1 = N3.frac (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307) (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH2 = N3.frac (79104480445214439848816721806261501487201185554668319369010890928602298319712) (395521707929810949677369811839952352861506484813322387588720937993792338566185) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395521707929810949677369811839952352861506484813322387588720937993792338566185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (79104480445214439848816721806261501487201185554668319369010890928602298319712 : Int) * (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) = (943029225089938380812854779969601960132192951629697190937078542207708032448230107971277497587552 : Int) * 4850900446498681540313569 * 395521707929810949677369811839952352861506484813322387588720937993792338566185 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH2) = N3.frac (943029225089938380812854779969601960132192951629697190937078542207708032448230107971277497587552) (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 + (943029225089938380812854779969601960132192951629697190937078542207708032448230107971277497587552 : Int) * 3) * (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) = (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307 : Int) * 3 * 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH2)) = N3.frac (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307) (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307 : Int) * 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 = (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307 : Int) * 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH2)) = q11EdgeS003G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 1 4 q11EdgeS003G034082F00LogH2 q11EdgeS003G034082F00LogH1 q11EdgeS003G034082F00LogH2_exact hBridge32
theorem q11EdgeS003G034082F00LogH0_exact : hsum (q11EdgeS003G034082F00LogY ^ 2) 0 6 = q11EdgeS003G034082F00LogH0 := by
  have hBridge1 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt2 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge6 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge8 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F00LogH0 = N3.frac (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332) (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F00LogH1 = N3.frac (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307) (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265) := rfl
  have hInt19 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11921312418492580321 : Int) * (639546419561438772279556965884505676172584142457378055229536007204967051749661223783665303789750942307 : Int) * (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) = (7624232673720246130564930814608669943140889903522435593819722454334031760414165957530557868877111059548958703997634540547 : Int) * 4850900446498681540313569 * 1918636429596641047023528459089177119711872030793279276597035210379274532124886326660671997536760064265 := rfl
  have hBridge23 : ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH1) = N3.frac (7624232673720246130564930814608669943140889903522435593819722454334031760414165957530557868877111059548958703997634540547) (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 + (7624232673720246130564930814608669943140889903522435593819722454334031760414165957530557868877111059548958703997634540547 : Int) * 1) * (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) = (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332 : Int) * 1 * 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH1)) = N3.frac (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332) (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332 : Int) * 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 = (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332 : Int) * 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F00LogY ^ 2) * q11EdgeS003G034082F00LogH1)) = q11EdgeS003G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 0 5 q11EdgeS003G034082F00LogH1 q11EdgeS003G034082F00LogH0 q11EdgeS003G034082F00LogH1_exact hBridge32
theorem q11EdgeS003G034082F00LogP0_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F00LogP0 := by
  have hBridge1 : q11EdgeS003G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082F00LogP1_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F00LogP1 := by
  have hBridge1 : q11EdgeS003G034082F00LogP1 = N3.frac (11921312418492580321) (4850900446498681540313569) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11921312418492580321 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 1 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP0 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11921312418492580321 : Int) * 4850900446498681540313569 = (11921312418492580321 : Int) * 4850900446498681540313569 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP0 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 0 q11EdgeS003G034082F00LogP0 q11EdgeS003G034082F00LogP1 q11EdgeS003G034082F00LogP0_exact hBridge19
theorem q11EdgeS003G034082F00LogP2_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F00LogP2 := by
  have hBridge1 : q11EdgeS003G034082F00LogP2 = N3.frac (142117689779305414519442087728636463041) (23531235141841107928886800962553061743730845517761) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP1 = N3.frac (11921312418492580321) (4850900446498681540313569) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23531235141841107928886800962553061743730845517761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11921312418492580321 : Int) * (11921312418492580321 : Int) * (23531235141841107928886800962553061743730845517761 : Int) = (142117689779305414519442087728636463041 : Int) * 4850900446498681540313569 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP1 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (142117689779305414519442087728636463041) (23531235141841107928886800962553061743730845517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23531235141841107928886800962553061743730845517761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23531235141841107928886800962553061743730845517761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142117689779305414519442087728636463041 : Int) * 23531235141841107928886800962553061743730845517761 = (142117689779305414519442087728636463041 : Int) * 23531235141841107928886800962553061743730845517761 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP1 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 1 q11EdgeS003G034082F00LogP1 q11EdgeS003G034082F00LogP2 q11EdgeS003G034082F00LogP1_exact hBridge19
theorem q11EdgeS003G034082F00LogP3_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F00LogP3 := by
  have hBridge1 : q11EdgeS003G034082F00LogP3 = N3.frac (1694229380053509694776531143112264125372553252995040416161) (114147679056222496299385227082237331273162044679169520227625090330098799009) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP2 = N3.frac (142117689779305414519442087728636463041) (23531235141841107928886800962553061743730845517761) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (23531235141841107928886800962553061743730845517761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (114147679056222496299385227082237331273162044679169520227625090330098799009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142117689779305414519442087728636463041 : Int) * (11921312418492580321 : Int) * (114147679056222496299385227082237331273162044679169520227625090330098799009 : Int) = (1694229380053509694776531143112264125372553252995040416161 : Int) * 23531235141841107928886800962553061743730845517761 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP2 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (1694229380053509694776531143112264125372553252995040416161) (114147679056222496299385227082237331273162044679169520227625090330098799009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114147679056222496299385227082237331273162044679169520227625090330098799009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114147679056222496299385227082237331273162044679169520227625090330098799009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1694229380053509694776531143112264125372553252995040416161 : Int) * 114147679056222496299385227082237331273162044679169520227625090330098799009 = (1694229380053509694776531143112264125372553252995040416161 : Int) * 114147679056222496299385227082237331273162044679169520227625090330098799009 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP2 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 2 q11EdgeS003G034082F00LogP2 q11EdgeS003G034082F00LogP3 q11EdgeS003G034082F00LogP2_exact hBridge19
theorem q11EdgeS003G034082F00LogP4_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F00LogP4 := by
  have hBridge1 : q11EdgeS003G034082F00LogP4 = N3.frac (20197437748206890680697239253977605219640463973208867531541908406898558967681) (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP3 = N3.frac (1694229380053509694776531143112264125372553252995040416161) (114147679056222496299385227082237331273162044679169520227625090330098799009) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (114147679056222496299385227082237331273162044679169520227625090330098799009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1694229380053509694776531143112264125372553252995040416161 : Int) * (11921312418492580321 : Int) * (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 : Int) = (20197437748206890680697239253977605219640463973208867531541908406898558967681 : Int) * 114147679056222496299385227082237331273162044679169520227625090330098799009 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP3 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (20197437748206890680697239253977605219640463973208867531541908406898558967681) (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20197437748206890680697239253977605219640463973208867531541908406898558967681 : Int) * 553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 = (20197437748206890680697239253977605219640463973208867531541908406898558967681 : Int) * 553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP3 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 3 q11EdgeS003G034082F00LogP3 q11EdgeS003G034082F00LogP4 q11EdgeS003G034082F00LogP3_exact hBridge19
theorem q11EdgeS003G034082F00LogP5_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F00LogP5 := by
  have hBridge1 : q11EdgeS003G034082F00LogP5 = N3.frac (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601) (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP4 = N3.frac (20197437748206890680697239253977605219640463973208867531541908406898558967681) (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20197437748206890680697239253977605219640463973208867531541908406898558967681 : Int) * (11921312418492580321 : Int) * (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 : Int) = (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601 : Int) * 553719027300617906788897102190238706987553255640196039421943783659242289213531407405677344166453121 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP4 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601) (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601 : Int) * 2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 = (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601 : Int) * 2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP4 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 4 q11EdgeS003G034082F00LogP4 q11EdgeS003G034082F00LogP5 q11EdgeS003G034082F00LogP4_exact hBridge19
theorem q11EdgeS003G034082F00LogP6_exact : (q11EdgeS003G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F00LogP6 := by
  have hBridge1 : q11EdgeS003G034082F00LogP6 = N3.frac (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921) (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081) := rfl
  have hBridge2 : q11EdgeS003G034082F00LogP5 = N3.frac (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601) (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849) := rfl
  have hBridge3 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hInt4 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge8 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge10 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge9.trans hBridge8
  have hInt11 : (2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240779965449429623474353738602670035614339569964998267059999718747311778755743456753395735605601 : Int) * (11921312418492580321 : Int) * (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 : Int) = (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921 : Int) * 2686035876767383037553050683243427638808038691038631762625387415998222200482097763735582108218971355517819663851016878698849 * 4850900446498681540313569 := rfl
  have hBridge15 : (q11EdgeS003G034082F00LogP5 * (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921) (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921 : Int) * 13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 = (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921 : Int) * 13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 := rfl
  have hBridge19 : (q11EdgeS003G034082F00LogP5 * (q11EdgeS003G034082F00LogY ^ 2)) = q11EdgeS003G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00LogY ^ 2) 5 q11EdgeS003G034082F00LogP5 q11EdgeS003G034082F00LogP6 q11EdgeS003G034082F00LogP5_exact hBridge19
def q11EdgeS003G034082F00LogPositive : QI := ⟨((2289817469855 : Rat) / 1099511627776), ((2289817469857 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F00LogPositive_exact : logPos q11EdgeS003G034082F00LogArgument q11EdgeS003G034082F00LogK = q11EdgeS003G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082F00LogArgument q11EdgeS003G034082F00LogK q11EdgeS003G034082F00LogDown q11EdgeS003G034082F00LogUp q11EdgeS003G034082F00LogY q11EdgeS003G034082F00LogH0 q11EdgeS003G034082F00LogP6 q11EdgeS003G034082F00LogPositive
    q11EdgeS003G034082F00LogDown_exact q11EdgeS003G034082F00LogUp_exact q11EdgeS003G034082F00LogY_exact q11EdgeS003G034082F00LogH0_exact q11EdgeS003G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00LogDown = N3.frac (1102964353137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F00LogUp = N3.frac (551482176569) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082F00LogY = N3.frac (3452725361) (2202475980913) := rfl
  have hBridge7 : q11EdgeS003G034082F00LogH0 = N3.frac (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332) (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785) := rfl
  have hBridge8 : q11EdgeS003G034082F00LogP6 = N3.frac (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921) (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1102964353137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102964353136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2202475980913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202475980912 rfl
  have hInt15 : (0 : Int) * 2202475980913 ≤ (3452725361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3452725361 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3452725361 : Int) * (9307121937231655945367451182369291377139797205338762579932561216156294258702229165509749535536604623980304684202477482326052332 : Int) * (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) = (32134935950599188614596629161295888405449193453270070156090943780707840126799881586989378714105205529046666747652990062258590157709591852 : Int) * 2202475980913 * 9307114312998982225121320617438476768469854064448859057496967396433839924670468751343792004978735746869245135243773484691511785 := rfl
  have hBridge21 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0) = N3.frac (32134935950599188614596629161295888405449193453270070156090943780707840126799881586989378714105205529046666747652990062258590157709591852) (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (32134935950599188614596629161295888405449193453270070156090943780707840126799881586989378714105205529046666747652990062258590157709591852 : Int) * (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) = (64269871901198377229193258322591776810898386906540140312181887561415680253599763173978757428210411058093333495305980124517180315419183704 : Int) * 1 * 20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) = N3.frac (64269871901198377229193258322591776810898386906540140312181887561415680253599763173978757428210411058093333495305980124517180315419183704) (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28697585064893075530772302459055493186539850792267984136754912285534251228069086818399714362556520960661859936030703466799869550620580559567339732963800690219953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3452725361 : Int) * (2870413192236499794013326481726642563354181871892506484027215803331693699918973613683087639064533240937856069977921 : Int) * (28697585064893075530772302459055493186539850792267984136754912285534251228069086818399714362556520960661859936030703466799869550620580559567339732963800690219953 : Int) = (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 2202475980913 * 13029692633922375923482794686785052537782999034237869880649384918377798970407003647966285667262215566342502007200096290823649135596288727184179382081 := rfl
  have hBridge31 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) = N3.frac (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481) (28697585064893075530772302459055493186539850792267984136754912285534251228069086818399714362556520960661859936030703466799869550620580559567339732963800690219953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2202475980913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3452725361 : Int) * (3452725361 : Int) * (4850900446498681540313569 : Int) = (11921312418492580321 : Int) * 2202475980913 * 2202475980913 := rfl
  have hBridge36 : (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) = N3.frac (11921312418492580321) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082F00LogY ^ 2) = (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogY) := pow_two q11EdgeS003G034082F00LogY
  have hBridge38 : (q11EdgeS003G034082F00LogY ^ 2) = N3.frac (11921312418492580321) (4850900446498681540313569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4850900446498681540313569 - (11921312418492580321 : Int) * 1) * (4850900446498681540313569 : Int) = (4850888525186263047733248 : Int) * 1 * 4850900446498681540313569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2)) = N3.frac (4850888525186263047733248) (4850900446498681540313569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28697585064893075530772302459055493186539850792267984136754912285534251228069086818399714362556520960661859936030703466799869550620580559567339732963800690219953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4850900446498681540313569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28697514539249231037991275713615820800960717547635520743174462158250085922681034393917506422753757625721625325756806057285469803755244277926242483664425085566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4850888525186263047733248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 4850900446498681540313569 * (28697514539249231037991275713615820800960717547635520743174462158250085922681034393917506422753757625721625325756806057285469803755244277926242483664425085566976 : Int) = (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 28697585064893075530772302459055493186539850792267984136754912285534251228069086818399714362556520960661859936030703466799869550620580559567339732963800690219953 * (4850888525186263047733248 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))) = N3.frac (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481) (28697514539249231037991275713615820800960717547635520743174462158250085922681034393917506422753757625721625325756806057285469803755244277926242483664425085566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28697514539249231037991275713615820800960717547635520743174462158250085922681034393917506422753757625721625325756806057285469803755244277926242483664425085566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * (14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 : Int) = (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 1 * 28697514539249231037991275713615820800960717547635520743174462158250085922681034393917506422753757625721625325756806057285469803755244277926242483664425085566976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2)))) = N3.frac (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481) (14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G034082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G034082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G034082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((551482176569 : Int) * 1099511627776 - (1102964353137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1102964353137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102964353137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1102964353137 : Int) = (1 : Int) * 1099511627776 * (1102964353137 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) / q11EdgeS003G034082F00LogDown) = N3.frac (1) (1102964353137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((64269871901198377229193258322591776810898386906540140312181887561415680253599763173978757428210411058093333495305980124517180315419183704 : Int) * 14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 - (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705) * (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) = (17320332451150791337080973307244221725746502424431589188141427850892979151239172046551420763788517695023720023074771535805106005459235988093531069533863482890959 : Int) * 20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 * 14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) = N3.frac (17320332451150791337080973307244221725746502424431589188141427850892979151239172046551420763788517695023720023074771535805106005459235988093531069533863482890959) (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17320332451150791337080973307244221725746502424431589188141427850892979151239172046551420763788517695023720023074771535805106005459235988093531069533863482890959 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880) * (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Int) = (1097175605636336023080412996888076601189259563169111426110880756177444043530107545931208408645049001921236689726473307037580688219886065266398183578335374462256129274861150940063 : Int) * 5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogK : Rat) * L2.lo)) = N3.frac (1097175605636336023080412996888076601189259563169111426110880756177444043530107545931208408645049001921236689726473307037580688219886065266398183578335374462256129274861150940063) (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((64269871901198377229193258322591776810898386906540140312181887561415680253599763173978757428210411058093333495305980124517180315419183704 : Int) * 14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 + (9910748425383931148661088315430481847875032974489710203257709418383327132794163841053413308183728236613659077780558546754481 : Int) * 20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705) * (613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320 : Int) = (1924481383461199037453441478582692150780309996673174850797714525818222446112729155958697474691641094465068030508992127437039256325553131179002328951549387093481 : Int) * 20498695725991855483044732017322779934064204220666960773384317932983401326195812691399432583058587993792458347997883353071517607872774559705 * 14348757269624615518995637856807910400480358773817760371587231079125042961340517196958753211376878812860812662878403028642734901877622138963121241832212542783488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) = N3.frac (1924481383461199037453441478582692150780309996673174850797714525818222446112729155958697474691641094465068030508992127437039256325553131179002328951549387093481) (613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1102964353137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1924481383461199037453441478582692150780309996673174850797714525818222446112729155958697474691641094465068030508992127437039256325553131179002328951549387093481 : Int) * 1102964353137 + (1 : Int) * 613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320) * (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) = (17320332456159358960407693105973354705686850857815987686948235074658786740998137352995973974899389777919283475876679382871093883849586459360985411420550316811569 : Int) * 613807949867275219423702286096782833798326458657759749229009329495904615568455457869902220708899815883490319467576129558605881913653835944533519789489092107960320 * 1102964353137 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) / q11EdgeS003G034082F00LogDown)) = N3.frac (17320332456159358960407693105973354705686850857815987686948235074658786740998137352995973974899389777919283475876679382871093883849586459360985411420550316811569) (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17320332456159358960407693105973354705686850857815987686948235074658786740998137352995973974899389777919283475876679382871093883849586459360985411420550316811569 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880) * (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Int) = (1097175605636813677312428562230516783293788019872106491324214040708801362486381789972921548925911730940915084369488424957113485699898473138536189135734679844452843202541758305377 : Int) * 5524271548805476974813320574871045504184938127919837743061083965463141540116099120829119986380098342951412875208185166027452937222884523500801678105401828971642880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) / q11EdgeS003G034082F00LogDown)) + ((q11EdgeS003G034082F00LogK : Rat) * L2.hi)) = N3.frac (1097175605636813677312428562230516783293788019872106491324214040708801362486381789972921548925911730940915084369488424957113485699898473138536189135734679844452843202541758305377) (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2289817469855 : Int) * 526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 ≤ (1097175605636336023080412996888076601189259563169111426110880756177444043530107545931208408645049001921236689726473307037580688219886065266398183578335374462256129274861150940063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382575795438584012356067441771732612669755759974737995280655537232295209201300176355876409953220116119277744721762167093396279402101214513737922133956242195670586493501741989888 rfl
  have hInt114 : (1097175605636336023080412996888076601189259563169111426110880756177444043530107545931208408645049001921236689726473307037580688219886065266398183578335374462256129274861150940063 : Int) * 1099511627776 < ((2289817469855 : Int)+1) * 526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144259793856371906415039333022945646625225064297402292410564170777724240043780687675831352419759843650105959960414915543194004680586594810603058215145952492329413506498258010111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogK : Rat) * L2.lo))) = N3.frac (2289817469855) 1099511627776 := root129_rdn_cert (2289817469855 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2289817469857 : Int)-1) * 526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 < (1097175605636813677312428562230516783293788019872106491324214040708801362486381789972921548925911730940915084369488424957113485699898473138536189135734679844452843202541758305377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380926588301157516620256148637003163798017262909950081462682909526591194524103426184181653616424586309964772321677827124199399491108372919641403775680788769985534958232563351551 rfl
  have hInt118 : (1097175605636813677312428562230516783293788019872106491324214040708801362486381789972921548925911730940915084369488424957113485699898473138536189135734679844452843202541758305377 : Int) * 1099511627776 ≤ (2289817469857 : Int) * 526835589294955918771106774794678259294980824272140287691219708010019449245080864031707762372979959769383704682177082636590284082687809324340980349102194688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909000993798402150850626157675095496963561362190206228536798483428254720977437847526108756555373459418932360499255512390884591579436404699576573421405918014465041767436648448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) / q11EdgeS003G034082F00LogDown)) + ((q11EdgeS003G034082F00LogK : Rat) * L2.hi))) = N3.frac (2289817469857) 1099511627776 := root129_rup_cert (2289817469857 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082F00LogPositive.lo = N3.frac (2289817469855) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G034082F00LogPositive.hi = N3.frac (2289817469857) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2289817469855 : Int) * 1099511627776 = (2289817469855 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogK : Rat) * L2.lo))) = q11EdgeS003G034082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2289817469857 : Int) * 1099511627776 = (2289817469857 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F00LogY * q11EdgeS003G034082F00LogP6) / ((1 : Rat) - (q11EdgeS003G034082F00LogY ^ 2))))) + ((q11EdgeS003G034082F00LogUp - q11EdgeS003G034082F00LogDown) / q11EdgeS003G034082F00LogDown)) + ((q11EdgeS003G034082F00LogK : Rat) * L2.hi))) = q11EdgeS003G034082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082F00LogValue : QI := ⟨((2289817469855 : Rat) / 1099511627776), ((2289817469857 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F00LogValue_exact : logI q11EdgeS003G034082F00LogArgument = q11EdgeS003G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082F00LogArgument q11EdgeS003G034082F00LogK q11EdgeS003G034082F00LogPositive q11EdgeS003G034082F00LogValue q11EdgeS003G034082F00LogK_exact q11EdgeS003G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00LogArgument = N3.frac (13724275694146365104244661386229773023103241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (13724275694146365104244661386229773023103241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13724275694146365104244661386229773023103240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F00LogPositive.lo = N3.frac (2289817469855) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082F00LogPositive.hi = N3.frac (2289817469857) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082F00LogValue.lo = N3.frac (2289817469855) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082F00LogValue.hi = N3.frac (2289817469857) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2289817469855 : Int) * 1099511627776 = (2289817469855 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082F00LogPositive.lo = q11EdgeS003G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2289817469857 : Int) * 1099511627776 = (2289817469857 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082F00LogPositive.hi = q11EdgeS003G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082F00AtanMagnitude : Rat := ((3653194808731330952829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082F00AtanReduced : Rat := ((615177522025000000000 : Rat) / 3653194808731330952829)
def q11EdgeS003G034082F00AtanRatio : Rat := ((-1192484720631330952829 : Rat) / 15227956756950323811316)
def q11EdgeS003G034082F00AtanDown : Rat := ((-86101558943 : Rat) / 1099511627776)
def q11EdgeS003G034082F00AtanUp : Rat := ((-43050779471 : Rat) / 549755813888)
def q11EdgeS003G034082F00AtanIndex : Nat := 1
theorem q11EdgeS003G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082F00AtanArgument = q11EdgeS003G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082F00AtanArgument = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (3653194808731330952829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3653194808731330952829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082F00AtanMagnitude = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3653194808731330952829 : Int) * 615177522025000000000 = (3653194808731330952829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082F00AtanArgument = q11EdgeS003G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082F00AtanMagnitude = q11EdgeS003G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G034082F00AtanMagnitude = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (3653194808731330952829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3038017286706330952828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (3653194808731330952829 : Int) = (615177522025000000000 : Int) * 1 * (3653194808731330952829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082F00AtanMagnitude) = N3.frac (615177522025000000000) (3653194808731330952829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082F00AtanReduced = N3.frac (615177522025000000000) (3653194808731330952829) := rfl
  have hInt14 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 3653194808731330952829 = (615177522025000000000 : Int) * 3653194808731330952829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082F00AtanMagnitude) = q11EdgeS003G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082F00AtanIndex_exact : atIdx q11EdgeS003G034082F00AtanReduced = q11EdgeS003G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G034082F00AtanReduced = N3.frac (615177522025000000000) (3653194808731330952829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3653194808731330952829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3653194808731330952828 rfl
  have hInt12 : (1 : Int) * 3653194808731330952829 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268225367468669047171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3653194808731330952829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3653194808731330952828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 3653194808731330952829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6038164249993992858486 rfl
  have hBridge25 : q11EdgeS003G034082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082F00AtanIndex]
theorem q11EdgeS003G034082F00AtanRatio_exact : (q11EdgeS003G034082F00AtanReduced - (q11EdgeS003G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082F00AtanReduced * ((q11EdgeS003G034082F00AtanIndex : Rat) / 4)) = q11EdgeS003G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G034082F00AtanReduced = N3.frac (615177522025000000000) (3653194808731330952829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14612779234925323811316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 3653194808731330952829) * (14612779234925323811316 : Int) = (-1192484720631330952829 : Int) * 3653194808731330952829 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082F00AtanReduced - ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1192484720631330952829) (14612779234925323811316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (3653194808731330952829 : Int) = (153794380506250000000 : Int) * 3653194808731330952829 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082F00AtanReduced * ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (3653194808731330952829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3653194808731330952829 + (153794380506250000000 : Int) * 1) * (3653194808731330952829 : Int) = (3806989189237580952829 : Int) * 1 * 3653194808731330952829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082F00AtanReduced * ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3806989189237580952829) (3653194808731330952829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14612779234925323811316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3653194808731330952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15227956756950323811316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3806989189237580952829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1192484720631330952829 : Int) * 3653194808731330952829 * (15227956756950323811316 : Int) = (-1192484720631330952829 : Int) * 14612779234925323811316 * (3806989189237580952829 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F00AtanReduced - ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F00AtanReduced * ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1192484720631330952829) (15227956756950323811316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082F00AtanRatio = N3.frac (-1192484720631330952829) (15227956756950323811316) := rfl
  have hInt35 : (15227956756950323811316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15227956756950323811316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1192484720631330952829 : Int) * 15227956756950323811316 = (-1192484720631330952829 : Int) * 15227956756950323811316 := rfl
  have hBridge38 : ((q11EdgeS003G034082F00AtanReduced - ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F00AtanReduced * ((q11EdgeS003G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082F00AtanDown_exact : rdn q11EdgeS003G034082F00AtanRatio = q11EdgeS003G034082F00AtanDown := by
  have hBridge1 : q11EdgeS003G034082F00AtanRatio = N3.frac (-1192484720631330952829) (15227956756950323811316) := rfl
  have hInt2 : 0 < (15227956756950323811316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86101558943 : Int) * 15227956756950323811316 ≤ (-1192484720631330952829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10650124232574122220684 rfl
  have hInt4 : (-1192484720631330952829 : Int) * 1099511627776 < ((-86101558943 : Int)+1) * 15227956756950323811316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4577832524376201590631 rfl
  have hBridge5 : (rdn q11EdgeS003G034082F00AtanRatio) = N3.frac (-86101558943) 1099511627776 := root129_rdn_cert (-86101558943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86101558943 : Int) * 1099511627776 = (-86101558943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082F00AtanRatio) = q11EdgeS003G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082F00AtanUp_exact : rup q11EdgeS003G034082F00AtanRatio = q11EdgeS003G034082F00AtanUp := by
  have hBridge1 : q11EdgeS003G034082F00AtanRatio = N3.frac (-1192484720631330952829) (15227956756950323811316) := rfl
  have hInt2 : 0 < (15227956756950323811316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86101558942 : Int)-1) * 15227956756950323811316 < (-1192484720631330952829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10650124232574122220683 rfl
  have hInt4 : (-1192484720631330952829 : Int) * 1099511627776 ≤ (-86101558942 : Int) * 15227956756950323811316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4577832524376201590632 rfl
  have hBridge5 : (rup q11EdgeS003G034082F00AtanRatio) = N3.frac (-86101558942) 1099511627776 := root129_rup_cert (-86101558942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F00AtanUp = N3.frac (-43050779471) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86101558942 : Int) * 549755813888 = (-43050779471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082F00AtanRatio) = q11EdgeS003G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082F00AtanH0 : Rat := ((8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G034082F00AtanH1 : Rat := ((2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G034082F00AtanH2 : Rat := ((1219087236383136232561338658302208839835590869519703085868134705833095902213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G034082F00AtanH3 : Rat := ((144002023949913904236164046225214700297326539842239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G034082F00AtanH4 : Rat := ((13231462709689186792272695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F00AtanP1 : Rat := ((7413478452414903277249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082F00AtanP2 : Rat := ((54959662764420069315271431406567960561008001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082F00AtanP3 : Rat := ((407442275656017880342568873055601487187186999393298852217810269249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082F00AtanP4 : Rat := ((3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082F00AtanP5 : Rat := ((22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082F00AtanP6 : Rat := ((166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082F00AtanH6_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 6 0 = q11EdgeS003G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082F00AtanH5_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 5 1 = q11EdgeS003G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7413478452414903277249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH6)) = q11EdgeS003G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 5 0 q11EdgeS003G034082F00AtanH6 q11EdgeS003G034082F00AtanH5 q11EdgeS003G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1a1876043de6b4c : q11EdgeS003G034082F00AtanH4 = N3.frac (13231462709689186792272695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanH4_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 4 2 = q11EdgeS003G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH4 = N3.frac (13231462709689186792272695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1a1876043de6b4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7413478452414903277249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7413478452414903277249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH5) = N3.frac (-7413478452414903277249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7413478452414903277249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13231462709689186792272695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH5)) = N3.frac (13231462709689186792272695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13231462709689186792272695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13231462709689186792272695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH5)) = q11EdgeS003G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 4 1 q11EdgeS003G034082F00AtanH5 q11EdgeS003G034082F00AtanH4 q11EdgeS003G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_deaa7d0ba4c91c09 : q11EdgeS003G034082F00AtanH3 = N3.frac (144002023949913904236164046225214700297326539842239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanH3_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 3 3 = q11EdgeS003G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH3 = N3.frac (144002023949913904236164046225214700297326539842239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_deaa7d0ba4c91c09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH4 = N3.frac (13231462709689186792272695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1a1876043de6b4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7413478452414903277249 : Int) * (13231462709689186792272695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-98091163692212095142964601956759806944397416055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH4) = N3.frac (-98091163692212095142964601956759806944397416055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-98091163692212095142964601956759806944397416055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144002023949913904236164046225214700297326539842239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH4)) = N3.frac (144002023949913904236164046225214700297326539842239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144002023949913904236164046225214700297326539842239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144002023949913904236164046225214700297326539842239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH4)) = q11EdgeS003G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 3 2 q11EdgeS003G034082F00AtanH4 q11EdgeS003G034082F00AtanH3 q11EdgeS003G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_253baebecfe91cad : q11EdgeS003G034082F00AtanH2 = N3.frac (1219087236383136232561338658302208839835590869519703085868134705833095902213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanH2_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 2 4 = q11EdgeS003G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH2 = N3.frac (1219087236383136232561338658302208839835590869519703085868134705833095902213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_253baebecfe91cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH3 = N3.frac (144002023949913904236164046225214700297326539842239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_deaa7d0ba4c91c09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7413478452414903277249 : Int) * (144002023949913904236164046225214700297326539842239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1067555901656821567977301942526738326571094203020170422027678332537920511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH3) = N3.frac (-1067555901656821567977301942526738326571094203020170422027678332537920511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1067555901656821567977301942526738326571094203020170422027678332537920511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219087236383136232561338658302208839835590869519703085868134705833095902213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH3)) = N3.frac (1219087236383136232561338658302208839835590869519703085868134705833095902213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219087236383136232561338658302208839835590869519703085868134705833095902213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219087236383136232561338658302208839835590869519703085868134705833095902213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH3)) = q11EdgeS003G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 2 3 q11EdgeS003G034082F00AtanH3 q11EdgeS003G034082F00AtanH2 q11EdgeS003G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4e5c342d6e75345 : q11EdgeS003G034082F00AtanH1 = N3.frac (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanH1_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 1 5 = q11EdgeS003G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH1 = N3.frac (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4e5c342d6e75345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH2 = N3.frac (1219087236383136232561338658302208839835590869519703085868134705833095902213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_253baebecfe91cad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7413478452414903277249 : Int) * (1219087236383136232561338658302208839835590869519703085868134705833095902213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9037676958540414165901734483884550572869215163775667210635388708031122727214322660911886131652037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH2) = N3.frac (-9037676958540414165901734483884550572869215163775667210635388708031122727214322660911886131652037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9037676958540414165901734483884550572869215163775667210635388708031122727214322660911886131652037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH2)) = N3.frac (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH2)) = q11EdgeS003G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 1 4 q11EdgeS003G034082F00AtanH2 q11EdgeS003G034082F00AtanH1 q11EdgeS003G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47b2dfda459d6209 : q11EdgeS003G034082F00AtanH0 = N3.frac (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanH0_exact : hsum (-q11EdgeS003G034082F00AtanDown ^ 2) 0 6 = q11EdgeS003G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge8 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (-7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F00AtanH0 = N3.frac (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47b2dfda459d6209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F00AtanH1 = N3.frac (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4e5c342d6e75345
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7413478452414903277249 : Int) * (2458027349530110731000348336141948141793254508158158282078197668326632660549425512615609324280093243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18222532791187991832332766956980292947311611492075791671428419671186450121782546735405390682529179772168152910132000528507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH1) = N3.frac (-18222532791187991832332766956980292947311611492075791671428419671186450121782546735405390682529179772168152910132000528507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18222532791187991832332766956980292947311611492075791671428419671186450121782546735405390682529179772168152910132000528507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH1)) = N3.frac (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F00AtanDown ^ 2)) * q11EdgeS003G034082F00AtanH1)) = q11EdgeS003G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F00AtanDown ^ 2) 0 5 q11EdgeS003G034082F00AtanH1 q11EdgeS003G034082F00AtanH0 q11EdgeS003G034082F00AtanH1_exact hBridge33
theorem q11EdgeS003G034082F00AtanP0_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_210b268bef9288f4 : q11EdgeS003G034082F00AtanP1 = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP1_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP1 = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_210b268bef9288f4
  have hBridge2 : q11EdgeS003G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP0 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7413478452414903277249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7413478452414903277249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP0 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 0 q11EdgeS003G034082F00AtanP0 q11EdgeS003G034082F00AtanP1 q11EdgeS003G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cbfbc20e02c4335b : q11EdgeS003G034082F00AtanP2 = N3.frac (54959662764420069315271431406567960561008001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP2_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP2 = N3.frac (54959662764420069315271431406567960561008001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cbfbc20e02c4335b
  have hBridge2 : q11EdgeS003G034082F00AtanP1 = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_210b268bef9288f4
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7413478452414903277249 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (54959662764420069315271431406567960561008001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP1 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (54959662764420069315271431406567960561008001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54959662764420069315271431406567960561008001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (54959662764420069315271431406567960561008001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP1 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 1 q11EdgeS003G034082F00AtanP1 q11EdgeS003G034082F00AtanP2 q11EdgeS003G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f9ff73aaea04498 : q11EdgeS003G034082F00AtanP3 = N3.frac (407442275656017880342568873055601487187186999393298852217810269249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP3_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP3 = N3.frac (407442275656017880342568873055601487187186999393298852217810269249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f9ff73aaea04498
  have hBridge2 : q11EdgeS003G034082F00AtanP2 = N3.frac (54959662764420069315271431406567960561008001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cbfbc20e02c4335b
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54959662764420069315271431406567960561008001 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (407442275656017880342568873055601487187186999393298852217810269249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP2 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (407442275656017880342568873055601487187186999393298852217810269249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407442275656017880342568873055601487187186999393298852217810269249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (407442275656017880342568873055601487187186999393298852217810269249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP2 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 2 q11EdgeS003G034082F00AtanP2 q11EdgeS003G034082F00AtanP3 q11EdgeS003G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c13d2b7fa5e448f5 : q11EdgeS003G034082F00AtanP4 = N3.frac (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP4_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP4 = N3.frac (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c13d2b7fa5e448f5
  have hBridge2 : q11EdgeS003G034082F00AtanP3 = N3.frac (407442275656017880342568873055601487187186999393298852217810269249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f9ff73aaea04498
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407442275656017880342568873055601487187186999393298852217810269249 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP3 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP3 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 3 q11EdgeS003G034082F00AtanP3 q11EdgeS003G034082F00AtanP4 q11EdgeS003G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_047a9bc79d028394 : q11EdgeS003G034082F00AtanP5 = N3.frac (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP5_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP5 = N3.frac (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047a9bc79d028394
  have hBridge2 : q11EdgeS003G034082F00AtanP4 = N3.frac (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c13d2b7fa5e448f5
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3020564531178781855505820988686699183395630620127640282882755110176219335225897186016001 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP4 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP4 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 4 q11EdgeS003G034082F00AtanP4 q11EdgeS003G034082F00AtanP5 q11EdgeS003G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_893312fd283a2aff : q11EdgeS003G034082F00AtanP6 = N3.frac (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanP6_exact : (q11EdgeS003G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G034082F00AtanP6 = N3.frac (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_893312fd283a2aff
  have hBridge2 : q11EdgeS003G034082F00AtanP5 = N3.frac (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047a9bc79d028394
  have hBridge3 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-86101558943 : Int) * (-86101558943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7413478452414903277249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F00AtanDown ^ 2) = (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanDown) := pow_two q11EdgeS003G034082F00AtanDown
  have hBridge10 : (q11EdgeS003G034082F00AtanDown ^ 2) = N3.frac (7413478452414903277249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22392890066022623568529147293179202477911944636954717955196501587741332496961368812986924032924817788653261249 : Int) * (7413478452414903277249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F00AtanP5 * (q11EdgeS003G034082F00AtanDown ^ 2)) = N3.frac (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F00AtanP5 * (q11EdgeS003G034082F00AtanDown ^ 2)) = q11EdgeS003G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F00AtanDown ^ 2) 5 q11EdgeS003G034082F00AtanP5 q11EdgeS003G034082F00AtanP6 q11EdgeS003G034082F00AtanP5_exact hBridge19
def q11EdgeS003G034082F00AtanSeries : QI := ⟨((-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967 : Rat) / (45045 * 2 ^ 520)), ((-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G034082F00AtanShifted : QI := ⟨((2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G034082F00AtanPositive : QI := ⟨((20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G034082F00AtanValue : QI := ⟨((192959767677 : Rat) / 137438953472), ((771839070709 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d427eaaac380b634 : q11EdgeS003G034082F00AtanSeries.lo = N3.frac (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7646528ec64c9466 : q11EdgeS003G034082F00AtanSeries.hi = N3.frac (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanSeries_exact : atser q11EdgeS003G034082F00AtanRatio = q11EdgeS003G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082F00AtanRatio q11EdgeS003G034082F00AtanDown q11EdgeS003G034082F00AtanUp q11EdgeS003G034082F00AtanH0 q11EdgeS003G034082F00AtanP6 q11EdgeS003G034082F00AtanSeries
    q11EdgeS003G034082F00AtanDown_exact q11EdgeS003G034082F00AtanUp_exact q11EdgeS003G034082F00AtanH0_exact q11EdgeS003G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00AtanDown = N3.frac (-86101558943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F00AtanUp = N3.frac (-43050779471) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082F00AtanH0 = N3.frac (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47b2dfda459d6209
  have hBridge7 : q11EdgeS003G034082F00AtanP6 = N3.frac (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_893312fd283a2aff
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-86101558943 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86101558942 rfl
  have hBridge11 : q11EdgeS003G034082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-86101558943 : Int) * (8929273294779950271325427164033455851605118960661183680286806250742157560166572192656315758433148406153236337975438064019333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-768824350908651702501135109698679928630966411351895804900364115543496716661675184544262523015951476817469382444401649755406407791045019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) = N3.frac (-768824350908651702501135109698679928630966411351895804900364115543496716661675184544262523015951476817469382444401649755406407791045019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082F00AtanDown) = N3.frac (86101558943) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-86101558943) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (86101558943 : Int) * (166009207991754460645267541293077954695064696051814571824901927941327648274523973948186835330506330986051549248326517686321875024001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) = N3.frac (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat)) = N3.frac (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-768824350908651702501135109698679928630966411351895804900364115543496716661675184544262523015951476817469382444401649755406407791045019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) - (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat))) = N3.frac (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-768824350908651702501135109698679928630966411351895804900364115543496716661675184544262523015951476817469382444401649755406407791045019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14293651606982793351231677020650637954070996518303691738088100423834561153584498188166405230186225743430184778441253006678774907249301641190943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12082870911305001861521208899068794775072035542873811910495140420105908870056150662268319406492795451746852225713372107688215928770600688374422194859246346767977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) + (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat))) = N3.frac (-12082870911305001861521208899068794775072035542873811910495140420105908870056150662268319406492795451746852225713372107688215928770600688374422194859246346767977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-43050779471 : Int) * 1099511627776 - (-86101558943 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G034082F00AtanUp - q11EdgeS003G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12082870911305001861521208899068794775072035542873811910495140420105908870056150662268319406492795451746852225713372107688215928770600688374422194859246346767977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) + (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F00AtanUp - q11EdgeS003G034082F00AtanDown)) = N3.frac (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082F00AtanSeries.lo = N3.frac (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d427eaaac380b634
  have hBridge53 : q11EdgeS003G034082F00AtanSeries.hi = N3.frac (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7646528ec64c9466
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) - (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat))) = q11EdgeS003G034082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082F00AtanDown * q11EdgeS003G034082F00AtanH0) + (((-q11EdgeS003G034082F00AtanDown) * q11EdgeS003G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F00AtanUp - q11EdgeS003G034082F00AtanDown)) = q11EdgeS003G034082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e4af345b0bf0bf26 : q11EdgeS003G034082F00AtanShifted.lo = N3.frac (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fe75ffe3b1ce096 : q11EdgeS003G034082F00AtanShifted.hi = N3.frac (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanShifted_exact : atanS q11EdgeS003G034082F00AtanReduced = q11EdgeS003G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082F00AtanReduced q11EdgeS003G034082F00AtanRatio q11EdgeS003G034082F00AtanIndex q11EdgeS003G034082F00AtanSeries q11EdgeS003G034082F00AtanShifted
    q11EdgeS003G034082F00AtanIndex_exact q11EdgeS003G034082F00AtanRatio_exact q11EdgeS003G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082F00AtanSeries.lo = N3.frac (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d427eaaac380b634
  have hBridge9 : q11EdgeS003G034082F00AtanSeries.hi = N3.frac (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7646528ec64c9466
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12082870911305100916526845289826718810593788651794833622501012264689653820592087835777113747065239444935097416257774078868730526653936972284529432519619800002967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082F00AtanSeries.lo) = N3.frac (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12082870911164382698072225029006210727856002366631366307158796794615458144809825792293183064134476263334357229872477703575852167442275234309948654047624505790057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082F00AtanSeries.hi) = N3.frac (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082F00AtanShifted.lo = N3.frac (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4af345b0bf0bf26
  have hBridge21 : q11EdgeS003G034082F00AtanShifted.hi = N3.frac (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe75ffe3b1ce096
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082F00AtanSeries.lo) = q11EdgeS003G034082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082F00AtanSeries.hi) = q11EdgeS003G034082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c526b51d3e402abd : q11EdgeS003G034082F00AtanPositive.lo = N3.frac (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4045c7d44fd4d03 : q11EdgeS003G034082F00AtanPositive.hi = N3.frac (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F00AtanPositive_exact : atanP q11EdgeS003G034082F00AtanMagnitude = q11EdgeS003G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082F00AtanMagnitude q11EdgeS003G034082F00AtanReduced q11EdgeS003G034082F00AtanShifted q11EdgeS003G034082F00AtanPositive
    q11EdgeS003G034082F00AtanReduced_exact q11EdgeS003G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00AtanMagnitude = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (3653194808731330952829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3038017286706330952828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082F00AtanShifted.lo = N3.frac (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4af345b0bf0bf26
  have hBridge24 : q11EdgeS003G034082F00AtanShifted.hi = N3.frac (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe75ffe3b1ce096
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2459895080769534401126535906075466489241928225241541300321235683549698218825166618608863001617581906434176601229610093478428227881134793594404678249103614605918897515155191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F00AtanShifted.hi) = N3.frac (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2459895080756114466017984397036437234581403284115853827709415731236356041629766795419800551625696664118063998480844949538281717608318040853080926950061625238105081720747034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F00AtanShifted.lo) = N3.frac (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082F00AtanPositive.lo = N3.frac (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c526b51d3e402abd
  have hBridge46 : q11EdgeS003G034082F00AtanPositive.hi = N3.frac (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4045c7d44fd4d03
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F00AtanShifted.hi) = q11EdgeS003G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F00AtanShifted.lo) = q11EdgeS003G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082F00AtanValue_exact : atanI q11EdgeS003G034082F00AtanArgument = q11EdgeS003G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082F00AtanArgument q11EdgeS003G034082F00AtanMagnitude q11EdgeS003G034082F00AtanPositive q11EdgeS003G034082F00AtanValue
    q11EdgeS003G034082F00AtanMagnitude_exact q11EdgeS003G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00AtanArgument = N3.frac (3653194808731330952829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (3653194808731330952829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3653194808731330952829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F00AtanPositive.lo = N3.frac (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c526b51d3e402abd
  have hBridge10 : q11EdgeS003G034082F00AtanPositive.hi = N3.frac (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4045c7d44fd4d03
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1543678141416 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9630790399210004739387764649789494099013543779406197473047676230489024781531796736279462537192377635552196362784131011193489731092479542538506105216910556872957197164899991552 rfl
  have hInt13 : (20701477897690962528846432721789931967687504588690385257566546643122918935359535033999742946082305445052500224768243000931800987578597301812699093729511329537566022216990820377 : Int) * 1099511627776 < ((1543678141416 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5114197594058166314086648339570426282146320316994787871179809737100009904373059796192227593689657640333972705868463328667529401018461210470212247309433635127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G034082F00AtanPositive.lo) = N3.frac (1543678141416) 1099511627776 := root129_rdn_cert (1543678141416 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1543678141418 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9641177182855023397036897392587668857090899634592988752261678209099290016695675522242981623699981642688748145820243465117903738486893379137936323665375578013317128443444330495 rfl
  have hInt17 : (20701477897704382464028709170795302077615401594762872332084165915918266039276072287026750569503714970030971278171418321251378343194677026253327940689108022670423429774030698471 : Int) * 1099511627776 ≤ (1543678141418 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5103810810413147656437515596772251524068964461807996591965807758489744669209181010228708507182053633197420922832350874743115393624047373870782028860968613986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G034082F00AtanPositive.hi) = N3.frac (1543678141418) 1099511627776 := root129_rup_cert (1543678141418 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082F00AtanValue.lo = N3.frac (192959767677) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G034082F00AtanValue.hi = N3.frac (771839070709) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543678141416 : Int) * 137438953472 = (192959767677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082F00AtanPositive.lo) = q11EdgeS003G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543678141418 : Int) * 549755813888 = (771839070709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082F00AtanPositive.hi) = q11EdgeS003G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082F00 : EV := ⟨⟨((852988373557 : Rat) / 1099511627776), ((426494186781 : Rat) / 549755813888)⟩, ⟨((2289817469855 : Rat) / 2199023255552), ((2289817469857 : Rat) / 2199023255552)⟩, ⟨((192959767677 : Rat) / 137438953472), ((771839070709 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082F00AtU_exact : edge q11EdgeS003G034082F00U q11EdgeS003G034082Y = q11EdgeS003G034082F00 := by
  refine q11Edge082_exact q11EdgeS003G034082F00U q11EdgeS003G034082Y q11EdgeS003G034082F00LogArgument q11EdgeS003G034082F00AtanArgument q11EdgeS003G034082F00LogValue q11EdgeS003G034082F00AtanValue q11EdgeS003G034082F00
    q11EdgeS003G034082F00LogArgument_exact q11EdgeS003G034082F00AtanArgument_exact q11EdgeS003G034082F00LogValue_exact q11EdgeS003G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F00U = N3.frac (3653194808731330952829) (1307732443485794605000) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (1307732443485794605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307732443485794604999 rfl
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (3653194808731330952829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3653194808731330952829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082F00LogValue.lo = N3.frac (2289817469855) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082F00LogValue.hi = N3.frac (2289817469857) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2289817469855 : Int) * (2199023255552 : Int) = (2289817469855 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) = N3.frac (2289817469855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2289817469857 : Int) * (2199023255552 : Int) = (2289817469857 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) = N3.frac (2289817469857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082F00AtanValue.lo = N3.frac (192959767677) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G034082F00AtanValue.hi = N3.frac (771839070709) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2289817469855 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (90794214303 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (90794214303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3653194808731330952829 : Int) * (90794214303 : Int) * (2875734055265103907352697896960000 : Int) = (331688952354559558081573410113187 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (331688952354559558081573410113187) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (192959767677 : Int) * (561666807668965606904823808 : Int) = (370951599156426720581015625 : Int) * 261546488697158921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.lo) = N3.frac (370951599156426720581015625) (561666807668965606904823808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (169160826780300229844276346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((331688952354559558081573410113187 : Int) * 561666807668965606904823808 + (370951599156426720581015625 : Int) * 2875734055265103907352697896960000) * (169160826780300229844276346880000 : Int) = (131233008237380256909198435889011 : Int) * 2875734055265103907352697896960000 * 561666807668965606904823808 := rfl
  have hBridge57 : ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.lo)) = N3.frac (131233008237380256909198435889011) (169160826780300229844276346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2289817469857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (90794214305 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (90794214305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3653194808731330952829 : Int) * (90794214305 : Int) * (575146811053020781470539579392000 : Int) = (66337790472373189539807214403769 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (66337790472373189539807214403769) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (132156895922109554565840896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (771839070709 : Int) * (132156895922109554565840896 : Int) = (87282729213389959534140625 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.hi) = N3.frac (87282729213389959534140625) (132156895922109554565840896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (132156895922109554565840896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((66337790472373189539807214403769 : Int) * 132156895922109554565840896 + (87282729213389959534140625 : Int) * 575146811053020781470539579392000) * (575146811053020781470539579392000 : Int) = (446192228009046293432387214403769 : Int) * 575146811053020781470539579392000 * 132156895922109554565840896 := rfl
  have hBridge77 : ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.hi)) = N3.frac (446192228009046293432387214403769) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (169160826780300229844276346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (852988373557 : Int) * 169160826780300229844276346880000 ≤ (131233008237380256909198435889011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137480861095290360902910828609536 rfl
  have hInt80 : (131233008237380256909198435889011 : Int) * 1099511627776 < ((852988373557 : Int)+1) * 169160826780300229844276346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31679965685009868941365518270463 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.lo))) = N3.frac (852988373557) 1099511627776 := root129_rdn_cert (852988373557 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (575146811053020781470539579392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((852988373562 : Int)-1) * 575146811053020781470539579392000 < (446192228009046293432387214403769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314655622694642643959253244575743 rfl
  have hInt84 : (446192228009046293432387214403769 : Int) * 1099511627776 ≤ (852988373562 : Int) * 575146811053020781470539579392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260491188358378137511286334816256 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.hi))) = N3.frac (852988373562) 1099511627776 := root129_rup_cert (852988373562 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082F00.g.lo = N3.frac (852988373557) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (852988373557 : Int) * 1099511627776 = (852988373557 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.lo))) = q11EdgeS003G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082F00.g.hi = N3.frac (426494186781) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (852988373562 : Int) * 549755813888 = (426494186781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F00AtanValue.hi))) = q11EdgeS003G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082F00.l.lo = N3.frac (2289817469855) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2289817469855 : Int) * 2199023255552 = (2289817469855 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.lo) = q11EdgeS003G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082F00.l.hi = N3.frac (2289817469857) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2289817469857 : Int) * 2199023255552 = (2289817469857 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F00LogValue.hi) = q11EdgeS003G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082F00.a.lo = N3.frac (192959767677) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (192959767677 : Int) * 137438953472 = (192959767677 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G034082F00AtanValue.lo = q11EdgeS003G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082F00.a.hi = N3.frac (771839070709) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (771839070709 : Int) * 549755813888 = (771839070709 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082F00AtanValue.hi = q11EdgeS003G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082F00_exact : edge (q11EdgeS003G034082X + frequencyEdge 0) q11EdgeS003G034082Y = q11EdgeS003G034082F00 := by
  rw [q11EdgeS003G034082F00U_exact]
  exact q11EdgeS003G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
