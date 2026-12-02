/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082E2U : Rat := ((459555391810380454681 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082E2LogArgument : Rat := ((358879960234346411906710951870984294811761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082E2AtanArgument : Rat := ((459555391810380454681 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082E2U_exact : q11EdgeS003G019082X - 2 = q11EdgeS003G019082E2U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 1 - (2 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (459555391810380454681 : Int) * 1272530280062142845000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082X - (2 : Rat)) = N3.frac (459555391810380454681) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082E2U = N3.frac (459555391810380454681) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (459555391810380454681 : Int) * 1272530280062142845000 = (459555391810380454681 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - (2 : Rat)) = q11EdgeS003G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082E2LogArgument_exact : q11EdgeS003G019082E2U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082E2LogArgument := by
  have hBridge1 : q11EdgeS003G019082E2U = N3.frac (459555391810380454681) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459555391810380454681 : Int) * (459555391810380454681 : Int) * (1619333313675035703899554933184694025000000 : Int) = (211191158141992295076085951870984294811761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082E2U * q11EdgeS003G019082E2U) = N3.frac (211191158141992295076085951870984294811761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2U ^ 2) = (q11EdgeS003G019082E2U * q11EdgeS003G019082E2U) := pow_two q11EdgeS003G019082E2U
  have hBridge8 : (q11EdgeS003G019082E2U ^ 2) = N3.frac (211191158141992295076085951870984294811761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211191158141992295076085951870984294811761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082E2U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082E2LogArgument = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 = (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082E2U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082E2AtanArgument_exact : q11EdgeS003G019082E2U / q11EdgeS003G019082Y = q11EdgeS003G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G019082E2U = N3.frac (459555391810380454681) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459555391810380454681 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (459555391810380454681 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082E2U / q11EdgeS003G019082Y) = N3.frac (459555391810380454681) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082E2AtanArgument = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (459555391810380454681 : Int) * 384303008175000000000 = (459555391810380454681 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082E2U / q11EdgeS003G019082Y) = q11EdgeS003G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082E2LogK : Int := -2
def q11EdgeS003G019082E2LogDown : Rat := ((487352030519 : Rat) / 549755813888)
def q11EdgeS003G019082E2LogUp : Rat := ((974704061039 : Rat) / 1099511627776)
def q11EdgeS003G019082E2LogY : Rat := ((-62403783369 : Rat) / 1037107844407)
theorem q11EdgeS003G019082E2LogK_exact : logRed q11EdgeS003G019082E2LogArgument = q11EdgeS003G019082E2LogK := by
  have hBridge1 : q11EdgeS003G019082E2LogArgument = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-234221158061876501377106671444945736130159 : Int) * 358879960234346411906710951870984294811761 + (51908571991595077430994742443665101148380 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082E2LogArgument.num = (358879960234346411906710951870984294811761 : Int) ∧ q11EdgeS003G019082E2LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-234221158061876501377106671444945736130159) (51908571991595077430994742443665101148380) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 358879960234346411906710951870984294811761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (358879960234346411906710951870984294811761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 358879960234346411906710951870984294811761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (358879960234346411906710951870984294811761 : Int) * 4 * (404833328418758925974888733296173506250000 : Int) = (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G019082E2LogArgument / pow2z (-2 : Int)) = N3.frac (358879960234346411906710951870984294811761) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (404833328418758925974888733296173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404833328418758925974888733296173506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (358879960234346411906710951870984294811761 : Int) * 3 ≤ (4 : Int) * 404833328418758925974888733296173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542693432971996468179422077571741140564717 rfl
  have hBridge43 : (q11EdgeS003G019082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (404833328418758925974888733296173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404833328418758925974888733296173506249999 rfl
  have hInt46 : (2 : Int) * 404833328418758925974888733296173506250000 ≤ (358879960234346411906710951870984294811761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266973223865521383770355389020605871935283 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 358879960234346411906710951870984294811761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G019082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G019082E2LogDown_exact : rdn (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK) = q11EdgeS003G019082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G019082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G019082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G019082E2LogArgument = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := rfl
  have hInt11 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (358879960234346411906710951870984294811761 : Int) * 4 * (404833328418758925974888733296173506250000 : Int) = (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK) = N3.frac (358879960234346411906710951870984294811761) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (404833328418758925974888733296173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (974704061038 : Int) * 404833328418758925974888733296173506250000 ≤ (358879960234346411906710951870984294811761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157673571377474996020330564072334131573536 rfl
  have hInt19 : (358879960234346411906710951870984294811761 : Int) * 1099511627776 < ((974704061038 : Int)+1) * 404833328418758925974888733296173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247159757041283929954558169223839374676463 rfl
  have hBridge20 : (rdn (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK)) = N3.frac (974704061038) 1099511627776 := root129_rdn_cert (974704061038 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G019082E2LogDown = N3.frac (487352030519) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (974704061038 : Int) * 549755813888 = (487352030519 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK)) = q11EdgeS003G019082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G019082E2LogUp_exact : rup (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK) = q11EdgeS003G019082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G019082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G019082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G019082E2LogArgument = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := rfl
  have hInt18 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (358879960234346411906710951870984294811761 : Int) * 4 * (404833328418758925974888733296173506250000 : Int) = (358879960234346411906710951870984294811761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK) = N3.frac (358879960234346411906710951870984294811761) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (404833328418758925974888733296173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((974704061039 : Int)-1) * 404833328418758925974888733296173506250000 < (358879960234346411906710951870984294811761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157673571377474996020330564072334131573535 rfl
  have hInt26 : (358879960234346411906710951870984294811761 : Int) * 1099511627776 ≤ (974704061039 : Int) * 404833328418758925974888733296173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247159757041283929954558169223839374676464 rfl
  have hBridge27 : (rup (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK)) = N3.frac (974704061039) 1099511627776 := root129_rup_cert (974704061039 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G019082E2LogUp = N3.frac (974704061039) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (974704061039 : Int) * 1099511627776 = (974704061039 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G019082E2LogArgument / pow2z q11EdgeS003G019082E2LogK)) = q11EdgeS003G019082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G019082E2LogY_exact : logCoordinate q11EdgeS003G019082E2LogDown = q11EdgeS003G019082E2LogY := by
  have hBridge1 : q11EdgeS003G019082E2LogDown = N3.frac (487352030519) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((487352030519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-62403783369 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082E2LogDown - (1 : Rat)) = N3.frac (-62403783369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((487352030519 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1037107844407 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082E2LogDown + (1 : Rat)) = N3.frac (1037107844407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62403783369 : Int) * 549755813888 * (1037107844407 : Int) = (-62403783369 : Int) * 549755813888 * (1037107844407 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082E2LogDown - (1 : Rat)) / (q11EdgeS003G019082E2LogDown + (1 : Rat))) = N3.frac (-62403783369) (1037107844407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082E2LogDown = ((q11EdgeS003G019082E2LogDown - (1 : Rat)) / (q11EdgeS003G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082E2LogDown = N3.frac (-62403783369) (1037107844407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt23 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62403783369 : Int) * 1037107844407 = (-62403783369 : Int) * 1037107844407 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082E2LogDown = q11EdgeS003G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082E2LogH0 : Rat := ((554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468 : Rat) / 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865)
def q11EdgeS003G019082E2LogH1 : Rat := ((516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769 : Rat) / 1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155)
def q11EdgeS003G019082E2LogH2 : Rat := ((96063650221186300264355919183119146826361374264741093280968613701920804448 : Rat) / 479075812121520996566214914691305105779959068501302375696067721831968442865)
def q11EdgeS003G019082E2LogH3 : Rat := ((12761837788567610857802293751845121905793430945175 : Rat) / 89081270375892701008588869470929674611552185658477)
def q11EdgeS003G019082E2LogH4 : Rat := ((11866567579844761061909588 : Rat) / 106483675412122877996983251)
def q11EdgeS003G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082E2LogP1 : Rat := ((3894232178765080990161 : Rat) / 1075592680930534121181649)
def q11EdgeS003G019082E2LogP2 : Rat := ((15165044262129429705907484122821736178805921 : Rat) / 1156899615271333779332322980141943826124054359201)
def q11EdgeS003G019082E2LogP3 : Rat := ((59056203357981179041439377075850454169081619628099888581329543281 : Rat) / 1244352758757197393678480297899493781246646931172213962846929147615502449)
def q11EdgeS003G019082E2LogP4 : Rat := ((229978567472344739081826031248079044804998606140945495168720512801731280569269384658241 : Rat) / 1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401)
def q11EdgeS003G019082E2LogP5 : Rat := ((895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801 : Rat) / 1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249)
def q11EdgeS003G019082E2LogP6 : Rat := ((3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961 : Rat) / 1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601)
theorem q11EdgeS003G019082E2LogH6_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 6 0 = q11EdgeS003G019082E2LogH6 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082E2LogH5_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 5 1 = q11EdgeS003G019082E2LogH5 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1075592680930534121181649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH6)) = q11EdgeS003G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 5 0 q11EdgeS003G019082E2LogH6 q11EdgeS003G019082E2LogH5 q11EdgeS003G019082E2LogH6_exact hBridge32
theorem q11EdgeS003G019082E2LogH4_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 4 2 = q11EdgeS003G019082E2LogH4 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH4 = N3.frac (11866567579844761061909588) (106483675412122877996983251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11831519490235875332998139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (1 : Int) * (11831519490235875332998139 : Int) = (3894232178765080990161 : Int) * 1075592680930534121181649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH5) = N3.frac (3894232178765080990161) (11831519490235875332998139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11831519490235875332998139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106483675412122877996983251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11831519490235875332998139 + (3894232178765080990161 : Int) * 9) * (106483675412122877996983251 : Int) = (11866567579844761061909588 : Int) * 9 * 11831519490235875332998139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH5)) = N3.frac (11866567579844761061909588) (106483675412122877996983251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106483675412122877996983251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106483675412122877996983251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11866567579844761061909588 : Int) * 106483675412122877996983251 = (11866567579844761061909588 : Int) * 106483675412122877996983251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH5)) = q11EdgeS003G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 4 1 q11EdgeS003G019082E2LogH5 q11EdgeS003G019082E2LogH4 q11EdgeS003G019082E2LogH5_exact hBridge32
theorem q11EdgeS003G019082E2LogH3_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 3 3 = q11EdgeS003G019082E2LogH3 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH3 = N3.frac (12761837788567610857802293751845121905793430945175) (89081270375892701008588869470929674611552185658477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH4 = N3.frac (11866567579844761061909588) (106483675412122877996983251) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106483675412122877996983251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12725895767984671572655552781561382087364597951211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (11866567579844761061909588 : Int) * (12725895767984671572655552781561382087364597951211 : Int) = (5134574368991326449534424326248545489833284852 : Int) * 1075592680930534121181649 * 106483675412122877996983251 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH4) = N3.frac (5134574368991326449534424326248545489833284852) (12725895767984671572655552781561382087364597951211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12725895767984671572655552781561382087364597951211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89081270375892701008588869470929674611552185658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12725895767984671572655552781561382087364597951211 + (5134574368991326449534424326248545489833284852 : Int) * 7) * (89081270375892701008588869470929674611552185658477 : Int) = (12761837788567610857802293751845121905793430945175 : Int) * 7 * 12725895767984671572655552781561382087364597951211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH4)) = N3.frac (12761837788567610857802293751845121905793430945175) (89081270375892701008588869470929674611552185658477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89081270375892701008588869470929674611552185658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89081270375892701008588869470929674611552185658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12761837788567610857802293751845121905793430945175 : Int) * 89081270375892701008588869470929674611552185658477 = (12761837788567610857802293751845121905793430945175 : Int) * 89081270375892701008588869470929674611552185658477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH4)) = q11EdgeS003G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 3 2 q11EdgeS003G019082E2LogH4 q11EdgeS003G019082E2LogH3 q11EdgeS003G019082E2LogH4_exact hBridge32
theorem q11EdgeS003G019082E2LogH2_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 2 4 = q11EdgeS003G019082E2LogH2 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH2 = N3.frac (96063650221186300264355919183119146826361374264741093280968613701920804448) (479075812121520996566214914691305105779959068501302375696067721831968442865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH3 = N3.frac (12761837788567610857802293751845121905793430945175) (89081270375892701008588869470929674611552185658477) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89081270375892701008588869470929674611552185658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95815162424304199313242982938261021155991813700260475139213544366393688573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (12761837788567610857802293751845121905793430945175 : Int) * (95815162424304199313242982938261021155991813700260475139213544366393688573 : Int) = (49697559376420190222587248971625134073912112896123628351013867105423175 : Int) * 1075592680930534121181649 * 89081270375892701008588869470929674611552185658477 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH3) = N3.frac (49697559376420190222587248971625134073912112896123628351013867105423175) (95815162424304199313242982938261021155991813700260475139213544366393688573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95815162424304199313242982938261021155991813700260475139213544366393688573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (479075812121520996566214914691305105779959068501302375696067721831968442865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95815162424304199313242982938261021155991813700260475139213544366393688573 + (49697559376420190222587248971625134073912112896123628351013867105423175 : Int) * 5) * (479075812121520996566214914691305105779959068501302375696067721831968442865 : Int) = (96063650221186300264355919183119146826361374264741093280968613701920804448 : Int) * 5 * 95815162424304199313242982938261021155991813700260475139213544366393688573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH3)) = N3.frac (96063650221186300264355919183119146826361374264741093280968613701920804448) (479075812121520996566214914691305105779959068501302375696067721831968442865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479075812121520996566214914691305105779959068501302375696067721831968442865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479075812121520996566214914691305105779959068501302375696067721831968442865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96063650221186300264355919183119146826361374264741093280968613701920804448 : Int) * 479075812121520996566214914691305105779959068501302375696067721831968442865 = (96063650221186300264355919183119146826361374264741093280968613701920804448 : Int) * 479075812121520996566214914691305105779959068501302375696067721831968442865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH3)) = q11EdgeS003G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 2 3 q11EdgeS003G019082E2LogH3 q11EdgeS003G019082E2LogH2 q11EdgeS003G019082E2LogH3_exact hBridge32
theorem q11EdgeS003G019082E2LogH1_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 1 5 = q11EdgeS003G019082E2LogH1 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH1 = N3.frac (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769) (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH2 = N3.frac (96063650221186300264355919183119146826361374264741093280968613701920804448) (479075812121520996566214914691305105779959068501302375696067721831968442865) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479075812121520996566214914691305105779959068501302375696067721831968442865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (96063650221186300264355919183119146826361374264741093280968613701920804448 : Int) * (515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385 : Int) = (374094157900976980451929908193971738682665133448405957252920389483780828237276208518681493036128 : Int) * 1075592680930534121181649 * 479075812121520996566214914691305105779959068501302375696067721831968442865 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH2) = N3.frac (374094157900976980451929908193971738682665133448405957252920389483780828237276208518681493036128) (515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385 + (374094157900976980451929908193971738682665133448405957252920389483780828237276208518681493036128 : Int) * 3) * (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 : Int) = (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769 : Int) * 3 * 515290437128759644184810225467641212868169620768146518148962324744486663070790498484176732342984385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH2)) = N3.frac (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769) (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769 : Int) * 1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 = (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769 : Int) * 1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH2)) = q11EdgeS003G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 1 4 q11EdgeS003G019082E2LogH2 q11EdgeS003G019082E2LogH1 q11EdgeS003G019082E2LogH2_exact hBridge32
theorem q11EdgeS003G019082E2LogH0_exact : hsum (q11EdgeS003G019082E2LogY ^ 2) 0 6 = q11EdgeS003G019082E2LogH0 := by
  have hBridge1 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt2 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge6 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge8 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E2LogH0 = N3.frac (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468) (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E2LogH1 = N3.frac (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769) (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155) := rfl
  have hInt19 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3894232178765080990161 : Int) * (516412719602462575126166015192223128084217616168491736020721085912938005555502327109732776822092769 : Int) * (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) = (670343676733166227647415009134355035048103191473103842971387475976648268725620561705205118582913436177361216215572748603 : Int) * 1075592680930534121181649 * 1545871311386278932554430676402923638604508862304439554446886974233459989212371495452530197028953155 := rfl
  have hBridge23 : ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH1) = N3.frac (670343676733166227647415009134355035048103191473103842971387475976648268725620561705205118582913436177361216215572748603) (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 + (670343676733166227647415009134355035048103191473103842971387475976648268725620561705205118582913436177361216215572748603 : Int) * 1) * (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) = (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468 : Int) * 1 * 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH1)) = N3.frac (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468) (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468 : Int) * 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 = (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468 : Int) * 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082E2LogY ^ 2) * q11EdgeS003G019082E2LogH1)) = q11EdgeS003G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 0 5 q11EdgeS003G019082E2LogH1 q11EdgeS003G019082E2LogH0 q11EdgeS003G019082E2LogH1_exact hBridge32
theorem q11EdgeS003G019082E2LogP0_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082E2LogP0 := by
  have hBridge1 : q11EdgeS003G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082E2LogP1_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082E2LogP1 := by
  have hBridge1 : q11EdgeS003G019082E2LogP1 = N3.frac (3894232178765080990161) (1075592680930534121181649) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3894232178765080990161 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP0 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3894232178765080990161 : Int) * 1075592680930534121181649 = (3894232178765080990161 : Int) * 1075592680930534121181649 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP0 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 0 q11EdgeS003G019082E2LogP0 q11EdgeS003G019082E2LogP1 q11EdgeS003G019082E2LogP0_exact hBridge19
theorem q11EdgeS003G019082E2LogP2_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082E2LogP2 := by
  have hBridge1 : q11EdgeS003G019082E2LogP2 = N3.frac (15165044262129429705907484122821736178805921) (1156899615271333779332322980141943826124054359201) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP1 = N3.frac (3894232178765080990161) (1075592680930534121181649) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1156899615271333779332322980141943826124054359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3894232178765080990161 : Int) * (3894232178765080990161 : Int) * (1156899615271333779332322980141943826124054359201 : Int) = (15165044262129429705907484122821736178805921 : Int) * 1075592680930534121181649 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP1 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (15165044262129429705907484122821736178805921) (1156899615271333779332322980141943826124054359201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1156899615271333779332322980141943826124054359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1156899615271333779332322980141943826124054359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15165044262129429705907484122821736178805921 : Int) * 1156899615271333779332322980141943826124054359201 = (15165044262129429705907484122821736178805921 : Int) * 1156899615271333779332322980141943826124054359201 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP1 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 1 q11EdgeS003G019082E2LogP1 q11EdgeS003G019082E2LogP2 q11EdgeS003G019082E2LogP1_exact hBridge19
theorem q11EdgeS003G019082E2LogP3_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082E2LogP3 := by
  have hBridge1 : q11EdgeS003G019082E2LogP3 = N3.frac (59056203357981179041439377075850454169081619628099888581329543281) (1244352758757197393678480297899493781246646931172213962846929147615502449) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP2 = N3.frac (15165044262129429705907484122821736178805921) (1156899615271333779332322980141943826124054359201) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1156899615271333779332322980141943826124054359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1244352758757197393678480297899493781246646931172213962846929147615502449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15165044262129429705907484122821736178805921 : Int) * (3894232178765080990161 : Int) * (1244352758757197393678480297899493781246646931172213962846929147615502449 : Int) = (59056203357981179041439377075850454169081619628099888581329543281 : Int) * 1156899615271333779332322980141943826124054359201 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP2 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (59056203357981179041439377075850454169081619628099888581329543281) (1244352758757197393678480297899493781246646931172213962846929147615502449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1244352758757197393678480297899493781246646931172213962846929147615502449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1244352758757197393678480297899493781246646931172213962846929147615502449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59056203357981179041439377075850454169081619628099888581329543281 : Int) * 1244352758757197393678480297899493781246646931172213962846929147615502449 = (59056203357981179041439377075850454169081619628099888581329543281 : Int) * 1244352758757197393678480297899493781246646931172213962846929147615502449 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP2 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 2 q11EdgeS003G019082E2LogP2 q11EdgeS003G019082E2LogP3 q11EdgeS003G019082E2LogP2_exact hBridge19
theorem q11EdgeS003G019082E2LogP4_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082E2LogP4 := by
  have hBridge1 : q11EdgeS003G019082E2LogP4 = N3.frac (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241) (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP3 = N3.frac (59056203357981179041439377075850454169081619628099888581329543281) (1244352758757197393678480297899493781246646931172213962846929147615502449) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1244352758757197393678480297899493781246646931172213962846929147615502449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59056203357981179041439377075850454169081619628099888581329543281 : Int) * (3894232178765080990161 : Int) * (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 : Int) = (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241 : Int) * 1244352758757197393678480297899493781246646931172213962846929147615502449 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP3 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241) (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241 : Int) * 1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 = (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241 : Int) * 1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP3 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 3 q11EdgeS003G019082E2LogP3 q11EdgeS003G019082E2LogP4 q11EdgeS003G019082E2LogP3_exact hBridge19
theorem q11EdgeS003G019082E2LogP5_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082E2LogP5 := by
  have hBridge1 : q11EdgeS003G019082E2LogP5 = N3.frac (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801) (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP4 = N3.frac (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241) (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229978567472344739081826031248079044804998606140945495168720512801731280569269384658241 : Int) * (3894232178765080990161 : Int) * (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 : Int) = (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801 : Int) * 1338416719814960114765740845370496656800440573423757189997304739596069254729325970088770733358401 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP4 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801) (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801 : Int) * 1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 = (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801 : Int) * 1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP4 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 4 q11EdgeS003G019082E2LogP4 q11EdgeS003G019082E2LogP5 q11EdgeS003G019082E2LogP4_exact hBridge19
theorem q11EdgeS003G019082E2LogP6_exact : (q11EdgeS003G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082E2LogP6 := by
  have hBridge1 : q11EdgeS003G019082E2LogP6 = N3.frac (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961) (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601) := rfl
  have hBridge2 : q11EdgeS003G019082E2LogP5 = N3.frac (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801) (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249) := rfl
  have hBridge3 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hInt4 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge8 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge10 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge9.trans hBridge8
  have hInt11 : (1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895589937877101238159010965845365570954354549507821767378714394609580018591815240099364755641568206868566801 : Int) * (3894232178765080990161 : Int) * (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 : Int) = (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961 : Int) * 1439591227868024480081830019838783560366740186239537760273225284672262275194901002408945569549881831581520167444341183249 * 1075592680930534121181649 := rfl
  have hBridge15 : (q11EdgeS003G019082E2LogP5 * (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961) (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961 : Int) * 1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 = (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961 : Int) * 1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 := rfl
  have hBridge19 : (q11EdgeS003G019082E2LogP5 * (q11EdgeS003G019082E2LogY ^ 2)) = q11EdgeS003G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2LogY ^ 2) 5 q11EdgeS003G019082E2LogP5 q11EdgeS003G019082E2LogP6 q11EdgeS003G019082E2LogP5_exact hBridge19
def q11EdgeS003G019082E2LogPositive : QI := ⟨((-25886315051 : Rat) / 17179869184), ((-828362081631 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082E2LogPositive_exact : logPos q11EdgeS003G019082E2LogArgument q11EdgeS003G019082E2LogK = q11EdgeS003G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082E2LogArgument q11EdgeS003G019082E2LogK q11EdgeS003G019082E2LogDown q11EdgeS003G019082E2LogUp q11EdgeS003G019082E2LogY q11EdgeS003G019082E2LogH0 q11EdgeS003G019082E2LogP6 q11EdgeS003G019082E2LogPositive
    q11EdgeS003G019082E2LogDown_exact q11EdgeS003G019082E2LogUp_exact q11EdgeS003G019082E2LogY_exact q11EdgeS003G019082E2LogH0_exact q11EdgeS003G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2LogDown = N3.frac (487352030519) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082E2LogUp = N3.frac (974704061039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082E2LogY = N3.frac (-62403783369) (1037107844407) := rfl
  have hBridge7 : q11EdgeS003G019082E2LogH0 = N3.frac (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468) (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865) := rfl
  have hBridge8 : q11EdgeS003G019082E2LogP6 = N3.frac (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961) (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (487352030519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487352030518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1037107844407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037107844406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62403783369 : Int) * 1 < (0 : Int) * 1037107844407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62403783368 rfl
  have hBridge16 : q11EdgeS003G019082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082E2LogY) = N3.frac (62403783369) (1037107844407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62403783369) (1037107844407))
  have hInt18 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62403783369 : Int) * (554912966405922591059151972647066025776243074893695141548163122074797624218762506489149249395287418595062625682286928299468 : Int) * (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) = (-34628668544244367891038495965916521765980442912352594317099362749830372756263523320208326508372470319497510426065769294100436629947692 : Int) * 1037107844407 * 554242622729189424831504557637931670741194971702222037705191734598820975950036885927444044276704505158885264466071355550865 := rfl
  have hBridge22 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0) = N3.frac (-34628668544244367891038495965916521765980442912352594317099362749830372756263523320208326508372470319497510426065769294100436629947692) (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34628668544244367891038495965916521765980442912352594317099362749830372756263523320208326508372470319497510426065769294100436629947692 : Int) * (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) = (-69257337088488735782076991931833043531960885824705188634198725499660745512527046640416653016744940638995020852131538588200873259895384 : Int) * 1 * 574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) = N3.frac (-69257337088488735782076991931833043531960885824705188634198725499660745512527046640416653016744940638995020852131538588200873259895384) (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1605872086157815793457737778893944017298585835898581157389126949629070501244222257166616679699624076042925684785547923830226984119454701254524324063356267607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62403783369 : Int) * (3487635155059227487451703077469016765097218899352830269687119680760832073969206317066328941564093884842690267718542947296052244961 : Int) * (1605872086157815793457737778893944017298585835898581157389126949629070501244222257166616679699624076042925684785547923830226984119454701254524324063356267607 : Int) = (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 1037107844407 * 1548413788226647894921805340873276861999283223109893753328318469476781706963130540581103299111789413198602124943254077806707413594805270724997601 := rfl
  have hBridge32 : ((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) = N3.frac (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609) (1605872086157815793457737778893944017298585835898581157389126949629070501244222257166616679699624076042925684785547923830226984119454701254524324063356267607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1037107844407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62403783369 : Int) * (-62403783369 : Int) * (1075592680930534121181649 : Int) = (3894232178765080990161 : Int) * 1037107844407 * 1037107844407 := rfl
  have hBridge37 : (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) = N3.frac (3894232178765080990161) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082E2LogY ^ 2) = (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogY) := pow_two q11EdgeS003G019082E2LogY
  have hBridge39 : (q11EdgeS003G019082E2LogY ^ 2) = N3.frac (3894232178765080990161) (1075592680930534121181649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1075592680930534121181649 - (3894232178765080990161 : Int) * 1) * (1075592680930534121181649 : Int) = (1071698448751769040191488 : Int) * 1 * 1075592680930534121181649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2)) = N3.frac (1071698448751769040191488) (1075592680930534121181649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1605872086157815793457737778893944017298585835898581157389126949629070501244222257166616679699624076042925684785547923830226984119454701254524324063356267607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1075592680930534121181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1600057953295284479242062440696199374800555101276469192092312594903992662224445882460439559663265455076165310767799941293037890940248314827728943717111824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1071698448751769040191488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 1075592680930534121181649 * (1600057953295284479242062440696199374800555101276469192092312594903992662224445882460439559663265455076165310767799941293037890940248314827728943717111824384 : Int) = (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 1605872086157815793457737778893944017298585835898581157389126949629070501244222257166616679699624076042925684785547923830226984119454701254524324063356267607 * (1071698448751769040191488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))) = N3.frac (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609) (1600057953295284479242062440696199374800555101276469192092312594903992662224445882460439559663265455076165310767799941293037890940248314827728943717111824384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1600057953295284479242062440696199374800555101276469192092312594903992662224445882460439559663265455076165310767799941293037890940248314827728943717111824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * (800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 : Int) = (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 1 * 1600057953295284479242062440696199374800555101276469192092312594903992662224445882460439559663265455076165310767799941293037890940248314827728943717111824384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2)))) = N3.frac (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609) (800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G019082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G019082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G019082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G019082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((974704061039 : Int) * 549755813888 - (487352030519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (974704061038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (487352030519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (974704061038 : Int) = (1 : Int) * 1099511627776 * (487352030519 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) / q11EdgeS003G019082E2LogDown) = N3.frac (1) (974704061038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-69257337088488735782076991931833043531960885824705188634198725499660745512527046640416653016744940638995020852131538588200873259895384 : Int) * 800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 - (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055) * (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) = (-37111490361205953108209793965511346707323783818744122649390425485312301779426190078866681889616021243382088346829173113184189428929796520514344403611957285161 : Int) * 574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 * 800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) = N3.frac (-37111490361205953108209793965511346707323783818744122649390425485312301779426190078866681889616021243382088346829173113184189428929796520514344403611957285161) (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37111490361205953108209793965511346707323783818744122649390425485312301779426190078866681889616021243382088346829173113184189428929796520514344403611957285161 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) * (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Int) = (-44260560903451542157401983807305152737571869649798775891728358095243754141151142406453732678490480440519272097172274810655804933587122283804952481049372198153578758631902937 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogK : Rat) * L2.hi)) = N3.frac (-44260560903451542157401983807305152737571869649798775891728358095243754141151142406453732678490480440519272097172274810655804933587122283804952481049372198153578758631902937) (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-69257337088488735782076991931833043531960885824705188634198725499660745512527046640416653016744940638995020852131538588200873259895384 : Int) * 800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 + (217641628686424756491426244696487147018556008419586634446580863967775401844161334987073518873460774818500876109872567947385628603452365853609 : Int) * 574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055) * (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) = (-37111490361205785524155705418448848309115367523640918361263942403603777912160934891807261885388081196772555782032562867509584827052477033580319745290250006231 : Int) * 574809371737151787705381850954471402620356789077398861016522476822416463291238743696350445762923274791037107673443377343206074194262055 * 800028976647642239621031220348099687400277550638234596046156297451996331112222941230219779831632727538082655383899970646518945470124157413864471858555912192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) = N3.frac (-37111490361205785524155705418448848309115367523640918361263942403603777912160934891807261885388081196772555782032562867509584827052477033580319745290250006231) (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (974704061038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37111490361205785524155705418448848309115367523640918361263942403603777912160934891807261885388081196772555782032562867509584827052477033580319745290250006231 : Int) * 974704061038 + (1 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) * (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) = (-37111490360889780730165897592991881917686068188060543178807750644139635402899981712987696454667575427926888296005717989252961473017679279154347895424169586391 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 * 974704061038 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) / q11EdgeS003G019082E2LogDown)) = N3.frac (-37111490360889780730165897592991881917686068188060543178807750644139635402899981712987696454667575427926888296005717989252961473017679279154347895424169586391) (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37111490360889780730165897592991881917686068188060543178807750644139635402899981712987696454667575427926888296005717989252961473017679279154347895424169586391 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920) * (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Int) = (-44260560903421389609693480209612839608705110381004562002617708170473007241023564747331549583521221418740929918704160689778009561524656595217972033642624065449923931196305703 : Int) * 308011156009342262254097019834018379649106856995720319477770174519018587478205832373634615235178600102161822322801488698909794005997800604337821665544026193920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) / q11EdgeS003G019082E2LogDown)) + ((q11EdgeS003G019082E2LogK : Rat) * L2.lo)) = N3.frac (-44260560903421389609693480209612839608705110381004562002617708170473007241023564747331549583521221418740929918704160689778009561524656595217972033642624065449923931196305703) (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1656724163264 : Int) * 29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 ≤ (-44260560903451542157401983807305152737571869649798775891728358095243754141151142406453732678490480440519272097172274810655804933587122283804952481049372198153578758631902937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4915394245602941113661239319981046070476945381345224223680977691058129792766933055669368901158307221900905241688804732129994483034577555146108291685285456818990934694821888 rfl
  have hInt115 : (-44260560903451542157401983807305152737571869649798775891728358095243754141151142406453732678490480440519272097172274810655804933587122283804952481049372198153578758631902937 : Int) * 1099511627776 < ((-1656724163264 : Int)+1) * 29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24458838619667889255725149442876236534609081477530080902296555126688851587524608270246407850853812081054895989962643393605268769795718065232178228847706543181009065305178111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogK : Rat) * L2.hi))) = N3.frac (-1656724163264) 1099511627776 := root129_rdn_cert (-1656724163264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1656724163262 : Int)-1) * 29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 < (-44260560903421389609693480209612839608705110381004562002617708170473007241023564747331549583521221418740929918704160689778009561524656595217972033642624065449923931196305703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8694238192902400200102296080109901315252552508828178859679312659890162461758581750113175865224630829139159169313372117035934840623859023646219126996272594972889496757993471 rfl
  have hInt119 : (-44260560903421389609693480209612839608705110381004562002617708170473007241023564747331549583521221418740929918704160689778009561524656595217972033642624065449923931196305703 : Int) * 1099511627776 ≤ (-1656724163262 : Int) * 29374232865270830369386388762857282605086026858875305125977532817746981380291541325915776752012119302955801231651448125735263252830295620378286520532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20679994672368430169284092682747381289833474350047126266298220157856818918532959575802600886787488473816642062338076008699328412206436596732067393536719405027110503242006528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) / q11EdgeS003G019082E2LogDown)) + ((q11EdgeS003G019082E2LogK : Rat) * L2.lo))) = N3.frac (-1656724163262) 1099511627776 := root129_rup_cert (-1656724163262 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082E2LogPositive.lo = N3.frac (-25886315051) (17179869184) := rfl
  have hBridge122 : q11EdgeS003G019082E2LogPositive.hi = N3.frac (-828362081631) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1656724163264 : Int) * 17179869184 = (-25886315051 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogK : Rat) * L2.hi))) = q11EdgeS003G019082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1656724163262 : Int) * 549755813888 = (-828362081631 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082E2LogY * q11EdgeS003G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E2LogY) * q11EdgeS003G019082E2LogP6) / ((1 : Rat) - (q11EdgeS003G019082E2LogY ^ 2))))) + ((q11EdgeS003G019082E2LogUp - q11EdgeS003G019082E2LogDown) / q11EdgeS003G019082E2LogDown)) + ((q11EdgeS003G019082E2LogK : Rat) * L2.lo))) = q11EdgeS003G019082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082E2LogValue : QI := ⟨((-25886315051 : Rat) / 17179869184), ((-828362081631 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082E2LogValue_exact : logI q11EdgeS003G019082E2LogArgument = q11EdgeS003G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082E2LogArgument q11EdgeS003G019082E2LogK q11EdgeS003G019082E2LogPositive q11EdgeS003G019082E2LogValue q11EdgeS003G019082E2LogK_exact q11EdgeS003G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2LogArgument = N3.frac (358879960234346411906710951870984294811761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (358879960234346411906710951870984294811761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358879960234346411906710951870984294811760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082E2LogPositive.lo = N3.frac (-25886315051) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G019082E2LogPositive.hi = N3.frac (-828362081631) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G019082E2LogValue.lo = N3.frac (-25886315051) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G019082E2LogValue.hi = N3.frac (-828362081631) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-25886315051 : Int) * 17179869184 = (-25886315051 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G019082E2LogPositive.lo = q11EdgeS003G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-828362081631 : Int) * 549755813888 = (-828362081631 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G019082E2LogPositive.hi = q11EdgeS003G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082E2AtanMagnitude : Rat := ((459555391810380454681 : Rat) / 384303008175000000000)
def q11EdgeS003G019082E2AtanReduced : Rat := ((384303008175000000000 : Rat) / 459555391810380454681)
def q11EdgeS003G019082E2AtanRatio : Rat := ((158545857268858635957 : Rat) / 2991130591766521818724)
def q11EdgeS003G019082E2AtanDown : Rat := ((58279974161 : Rat) / 1099511627776)
def q11EdgeS003G019082E2AtanUp : Rat := ((29139987081 : Rat) / 549755813888)
def q11EdgeS003G019082E2AtanIndex : Nat := 3
theorem q11EdgeS003G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082E2AtanArgument = q11EdgeS003G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082E2AtanArgument = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (459555391810380454681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459555391810380454681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082E2AtanMagnitude = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (459555391810380454681 : Int) * 384303008175000000000 = (459555391810380454681 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082E2AtanArgument = q11EdgeS003G019082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082E2AtanMagnitude = q11EdgeS003G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G019082E2AtanMagnitude = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (459555391810380454681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75252383635380454680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (459555391810380454681 : Int) = (384303008175000000000 : Int) * 1 * (459555391810380454681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082E2AtanMagnitude) = N3.frac (384303008175000000000) (459555391810380454681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082E2AtanReduced = N3.frac (384303008175000000000) (459555391810380454681) := rfl
  have hInt14 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 459555391810380454681 = (384303008175000000000 : Int) * 459555391810380454681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082E2AtanMagnitude) = q11EdgeS003G019082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082E2AtanIndex_exact : atIdx q11EdgeS003G019082E2AtanReduced = q11EdgeS003G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G019082E2AtanReduced = N3.frac (384303008175000000000) (459555391810380454681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (459555391810380454681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459555391810380454680 rfl
  have hInt12 : (1 : Int) * 459555391810380454681 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2614868673589619545319 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (459555391810380454681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459555391810380454680 rfl
  have hInt24 : (3 : Int) * 459555391810380454681 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695757889968858635957 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (459555391810380454681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459555391810380454680 rfl
  have hInt36 : (5 : Int) * 459555391810380454681 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 776647106348097726595 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G019082E2AtanIndex]
theorem q11EdgeS003G019082E2AtanRatio_exact : (q11EdgeS003G019082E2AtanReduced - (q11EdgeS003G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082E2AtanReduced * ((q11EdgeS003G019082E2AtanIndex : Rat) / 4)) = q11EdgeS003G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G019082E2AtanReduced = N3.frac (384303008175000000000) (459555391810380454681) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G019082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G019082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G019082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1838221567241521818724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 4 - (3 : Int) * 459555391810380454681) * (1838221567241521818724 : Int) = (158545857268858635957 : Int) * 459555391810380454681 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082E2AtanReduced - ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (158545857268858635957) (1838221567241521818724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (3 : Int) * (459555391810380454681 : Int) = (288227256131250000000 : Int) * 459555391810380454681 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082E2AtanReduced * ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (288227256131250000000) (459555391810380454681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 459555391810380454681 + (288227256131250000000 : Int) * 1) * (459555391810380454681 : Int) = (747782647941630454681 : Int) * 1 * 459555391810380454681 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082E2AtanReduced * ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (747782647941630454681) (459555391810380454681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838221567241521818724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (459555391810380454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2991130591766521818724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (747782647941630454681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (158545857268858635957 : Int) * 459555391810380454681 * (2991130591766521818724 : Int) = (158545857268858635957 : Int) * 1838221567241521818724 * (747782647941630454681 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082E2AtanReduced - ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082E2AtanReduced * ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (158545857268858635957) (2991130591766521818724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082E2AtanRatio = N3.frac (158545857268858635957) (2991130591766521818724) := rfl
  have hInt35 : (2991130591766521818724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2991130591766521818724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (158545857268858635957 : Int) * 2991130591766521818724 = (158545857268858635957 : Int) * 2991130591766521818724 := rfl
  have hBridge38 : ((q11EdgeS003G019082E2AtanReduced - ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082E2AtanReduced * ((q11EdgeS003G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082E2AtanDown_exact : rdn q11EdgeS003G019082E2AtanRatio = q11EdgeS003G019082E2AtanDown := by
  have hBridge1 : q11EdgeS003G019082E2AtanRatio = N3.frac (158545857268858635957) (2991130591766521818724) := rfl
  have hInt2 : 0 < (2991130591766521818724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58279974161 : Int) * 2991130591766521818724 ≤ (158545857268858635957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2494589554638627551068 rfl
  have hInt4 : (158545857268858635957 : Int) * 1099511627776 < ((58279974161 : Int)+1) * 2991130591766521818724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496541037127894267655 rfl
  have hBridge5 : (rdn q11EdgeS003G019082E2AtanRatio) = N3.frac (58279974161) 1099511627776 := root129_rdn_cert (58279974161 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58279974161 : Int) * 1099511627776 = (58279974161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082E2AtanRatio) = q11EdgeS003G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082E2AtanUp_exact : rup q11EdgeS003G019082E2AtanRatio = q11EdgeS003G019082E2AtanUp := by
  have hBridge1 : q11EdgeS003G019082E2AtanRatio = N3.frac (158545857268858635957) (2991130591766521818724) := rfl
  have hInt2 : 0 < (2991130591766521818724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58279974162 : Int)-1) * 2991130591766521818724 < (158545857268858635957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494589554638627551067 rfl
  have hInt4 : (158545857268858635957 : Int) * 1099511627776 ≤ (58279974162 : Int) * 2991130591766521818724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496541037127894267656 rfl
  have hBridge5 : (rup q11EdgeS003G019082E2AtanRatio) = N3.frac (58279974162) 1099511627776 := root129_rup_cert (58279974162 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082E2AtanUp = N3.frac (29139987081) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58279974162 : Int) * 549755813888 = (29139987081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082E2AtanRatio) = q11EdgeS003G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082E2AtanH0 : Rat := ((8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082E2AtanH1 : Rat := ((2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082E2AtanH2 : Rat := ((1221973157822672864423981262871042183403718656482517691737978056187595958693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082E2AtanH3 : Rat := ((144373212770830523127142007860283919816351584892415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082E2AtanH4 : Rat := ((13267615017267059472882647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082E2AtanP1 : Rat := ((3396555388206827653921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082E2AtanP2 : Rat := ((11536588505156833708668321431122464946674241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082E2AtanP3 : Rat := ((39184661848715394852970973787919477725199710567919701637473348961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082E2AtanP4 : Rat := ((133092874337316786946263548572039816622939232495070876626063588535081666691766572926081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082E2AtanP5 : Rat := ((452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082E2AtanP6 : Rat := ((1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082E2AtanH6_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 6 0 = q11EdgeS003G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082E2AtanH5_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 5 1 = q11EdgeS003G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3396555388206827653921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH6)) = q11EdgeS003G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 5 0 q11EdgeS003G019082E2AtanH6 q11EdgeS003G019082E2AtanH5 q11EdgeS003G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1af6f66032ffbf6b : q11EdgeS003G019082E2AtanH4 = N3.frac (13267615017267059472882647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanH4_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 4 2 = q11EdgeS003G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH4 = N3.frac (13267615017267059472882647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af6f66032ffbf6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3396555388206827653921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3396555388206827653921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH5) = N3.frac (-3396555388206827653921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3396555388206827653921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267615017267059472882647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH5)) = N3.frac (13267615017267059472882647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267615017267059472882647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267615017267059472882647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH5)) = q11EdgeS003G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 4 1 q11EdgeS003G019082E2AtanH5 q11EdgeS003G019082E2AtanH4 q11EdgeS003G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52499a7621ef949e : q11EdgeS003G019082E2AtanH3 = N3.frac (144373212770830523127142007860283919816351584892415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanH3_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 3 3 = q11EdgeS003G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH3 = N3.frac (144373212770830523127142007860283919816351584892415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52499a7621ef949e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH4 = N3.frac (13267615017267059472882647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af6f66032ffbf6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3396555388206827653921 : Int) * (13267615017267059472882647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45064189275552253574684368375442732797962408887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH4) = N3.frac (-45064189275552253574684368375442732797962408887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45064189275552253574684368375442732797962408887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144373212770830523127142007860283919816351584892415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH4)) = N3.frac (144373212770830523127142007860283919816351584892415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144373212770830523127142007860283919816351584892415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144373212770830523127142007860283919816351584892415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH4)) = q11EdgeS003G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 3 2 q11EdgeS003G019082E2AtanH4 q11EdgeS003G019082E2AtanH3 q11EdgeS003G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2be0036048a09892 : q11EdgeS003G019082E2AtanH2 = N3.frac (1221973157822672864423981262871042183403718656482517691737978056187595958693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanH2_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 2 4 = q11EdgeS003G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH2 = N3.frac (1221973157822672864423981262871042183403718656482517691737978056187595958693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2be0036048a09892
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH3 = N3.frac (144373212770830523127142007860283919816351584892415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52499a7621ef949e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3396555388206827653921 : Int) * (144373212770830523127142007860283919816351584892415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-490371613749495195448781028760069612945536810457249248059008261637909215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH3) = N3.frac (-490371613749495195448781028760069612945536810457249248059008261637909215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-490371613749495195448781028760069612945536810457249248059008261637909215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221973157822672864423981262871042183403718656482517691737978056187595958693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH3)) = N3.frac (1221973157822672864423981262871042183403718656482517691737978056187595958693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221973157822672864423981262871042183403718656482517691737978056187595958693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221973157822672864423981262871042183403718656482517691737978056187595958693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH3)) = q11EdgeS003G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 2 3 q11EdgeS003G019082E2AtanH3 q11EdgeS003G019082E2AtanH2 q11EdgeS003G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09b061134805efa1 : q11EdgeS003G019082E2AtanH1 = N3.frac (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanH1_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 1 5 = q11EdgeS003G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH1 = N3.frac (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09b061134805efa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH2 = N3.frac (1221973157822672864423981262871042183403718656482517691737978056187595958693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2be0036048a09892
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3396555388206827653921 : Int) * (1221973157822672864423981262871042183403718656482517691737978056187595958693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4150499513446711707607566371905963626865265221473433125785369703303288078683194977481534015485253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH2) = N3.frac (-4150499513446711707607566371905963626865265221473433125785369703303288078683194977481534015485253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4150499513446711707607566371905963626865265221473433125785369703303288078683194977481534015485253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH2)) = N3.frac (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH2)) = q11EdgeS003G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 1 4 q11EdgeS003G019082E2AtanH2 q11EdgeS003G019082E2AtanH1 q11EdgeS003G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2111bcf118a5961d : q11EdgeS003G019082E2AtanH0 = N3.frac (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanH0_exact : hsum (-q11EdgeS003G019082E2AtanDown ^ 2) 0 6 = q11EdgeS003G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge8 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (-3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082E2AtanH0 = N3.frac (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2111bcf118a5961d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E2AtanH1 = N3.frac (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09b061134805efa1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3396555388206827653921 : Int) * (2462914526975204433458642504253926728739258458100460516163047687331360495197956640299039676396260027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8365425607290500794287670674501096735592834690742666404473034835593967685218957797748975302475627077894208977323082115867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH1) = N3.frac (-8365425607290500794287670674501096735592834690742666404473034835593967685218957797748975302475627077894208977323082115867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8365425607290500794287670674501096735592834690742666404473034835593967685218957797748975302475627077894208977323082115867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH1)) = N3.frac (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082E2AtanDown ^ 2)) * q11EdgeS003G019082E2AtanH1)) = q11EdgeS003G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E2AtanDown ^ 2) 0 5 q11EdgeS003G019082E2AtanH1 q11EdgeS003G019082E2AtanH0 q11EdgeS003G019082E2AtanH1_exact hBridge33
theorem q11EdgeS003G019082E2AtanP0_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6bc8f8ad8b37b462 : q11EdgeS003G019082E2AtanP1 = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP1_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP1 = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bc8f8ad8b37b462
  have hBridge2 : q11EdgeS003G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP0 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3396555388206827653921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3396555388206827653921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP0 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 0 q11EdgeS003G019082E2AtanP0 q11EdgeS003G019082E2AtanP1 q11EdgeS003G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4b64be5c0741071 : q11EdgeS003G019082E2AtanP2 = N3.frac (11536588505156833708668321431122464946674241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP2_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP2 = N3.frac (11536588505156833708668321431122464946674241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4b64be5c0741071
  have hBridge2 : q11EdgeS003G019082E2AtanP1 = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bc8f8ad8b37b462
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3396555388206827653921 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11536588505156833708668321431122464946674241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP1 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (11536588505156833708668321431122464946674241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11536588505156833708668321431122464946674241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11536588505156833708668321431122464946674241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP1 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 1 q11EdgeS003G019082E2AtanP1 q11EdgeS003G019082E2AtanP2 q11EdgeS003G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3723842550fc9313 : q11EdgeS003G019082E2AtanP3 = N3.frac (39184661848715394852970973787919477725199710567919701637473348961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP3_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP3 = N3.frac (39184661848715394852970973787919477725199710567919701637473348961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3723842550fc9313
  have hBridge2 : q11EdgeS003G019082E2AtanP2 = N3.frac (11536588505156833708668321431122464946674241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4b64be5c0741071
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11536588505156833708668321431122464946674241 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39184661848715394852970973787919477725199710567919701637473348961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP2 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (39184661848715394852970973787919477725199710567919701637473348961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39184661848715394852970973787919477725199710567919701637473348961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39184661848715394852970973787919477725199710567919701637473348961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP2 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 2 q11EdgeS003G019082E2AtanP2 q11EdgeS003G019082E2AtanP3 q11EdgeS003G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f87c4510b23d54bb : q11EdgeS003G019082E2AtanP4 = N3.frac (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP4_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP4 = N3.frac (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f87c4510b23d54bb
  have hBridge2 : q11EdgeS003G019082E2AtanP3 = N3.frac (39184661848715394852970973787919477725199710567919701637473348961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3723842550fc9313
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39184661848715394852970973787919477725199710567919701637473348961 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP3 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP3 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 3 q11EdgeS003G019082E2AtanP3 q11EdgeS003G019082E2AtanP4 q11EdgeS003G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e33a03b52fbee97 : q11EdgeS003G019082E2AtanP5 = N3.frac (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP5_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP5 = N3.frac (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e33a03b52fbee97
  have hBridge2 : q11EdgeS003G019082E2AtanP4 = N3.frac (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f87c4510b23d54bb
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133092874337316786946263548572039816622939232495070876626063588535081666691766572926081 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP4 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP4 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 4 q11EdgeS003G019082E2AtanP4 q11EdgeS003G019082E2AtanP5 q11EdgeS003G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_168f6ce548f45843 : q11EdgeS003G019082E2AtanP6 = N3.frac (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanP6_exact : (q11EdgeS003G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G019082E2AtanP6 = N3.frac (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_168f6ce548f45843
  have hBridge2 : q11EdgeS003G019082E2AtanP5 = N3.frac (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e33a03b52fbee97
  have hBridge3 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58279974161 : Int) * (58279974161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3396555388206827653921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E2AtanDown ^ 2) = (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanDown) := pow_two q11EdgeS003G019082E2AtanDown
  have hBridge10 : (q11EdgeS003G019082E2AtanDown ^ 2) = N3.frac (3396555388206827653921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452057319462347549117969220996627032949291439457239247974443419478628230040013102836371915999699689382813601 : Int) * (3396555388206827653921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E2AtanP5 * (q11EdgeS003G019082E2AtanDown ^ 2)) = N3.frac (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E2AtanP5 * (q11EdgeS003G019082E2AtanDown ^ 2)) = q11EdgeS003G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E2AtanDown ^ 2) 5 q11EdgeS003G019082E2AtanP5 q11EdgeS003G019082E2AtanP6 q11EdgeS003G019082E2AtanP5_exact hBridge19
def q11EdgeS003G019082E2AtanSeries : QI := ⟨((8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399 : Rat) / (45045 * 2 ^ 520)), ((8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082E2AtanShifted : QI := ⟨((10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082E2AtanPositive : QI := ⟨((12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082E2AtanValue : QI := ⟨((961346389041 : Rat) / 1099511627776), ((961346389043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_13fac6354dca8a8a : q11EdgeS003G019082E2AtanSeries.lo = N3.frac (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72c91b956dc5d748 : q11EdgeS003G019082E2AtanSeries.hi = N3.frac (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanSeries_exact : atser q11EdgeS003G019082E2AtanRatio = q11EdgeS003G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082E2AtanRatio q11EdgeS003G019082E2AtanDown q11EdgeS003G019082E2AtanUp q11EdgeS003G019082E2AtanH0 q11EdgeS003G019082E2AtanP6 q11EdgeS003G019082E2AtanSeries
    q11EdgeS003G019082E2AtanDown_exact q11EdgeS003G019082E2AtanUp_exact q11EdgeS003G019082E2AtanH0_exact q11EdgeS003G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2AtanDown = N3.frac (58279974161) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082E2AtanUp = N3.frac (29139987081) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082E2AtanH0 = N3.frac (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2111bcf118a5961d
  have hBridge7 : q11EdgeS003G019082E2AtanP6 = N3.frac (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_168f6ce548f45843
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58279974161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58279974161 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58279974161 : Int) * (8939130401963847762363472260315935047816837737462516805553761635577750042603135781593972173813201958847510281908246982431973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (520972288848262591246680831621452960283319602800045181133701489417824370789427402528871237683186411002307484568794459908941607380249653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) = N3.frac (520972288848262591246680831621452960283319602800045181133701489417824370789427402528871237683186411002307484568794459908941607380249653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58279974161 : Int) * (1535437724198171785907446361873450165432989712149910877094893685989435349407831509848013719676409900488751501171831957552879779521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) = N3.frac (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat)) = N3.frac (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((520972288848262591246680831621452960283319602800045181133701489417824370789427402528871237683186411002307484568794459908941607380249653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) - ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat))) = N3.frac (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((520972288848262591246680831621452960283319602800045181133701489417824370789427402528871237683186411002307484568794459908941607380249653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (89485270892094096126125197907478131193355815801075633675543250764506339882468427044983856619914666281729018759444327707215882341623256956881 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8187619066801137751330627034256253405195593202439850753550159920182148240133709407401287468661511268638755878861344729972606555906081930237567461441498768032729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) + ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat))) = N3.frac (8187619066801137751330627034256253405195593202439850753550159920182148240133709407401287468661511268638755878861344729972606555906081930237567461441498768032729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29139987081 : Int) * 1099511627776 - (58279974161 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G019082E2AtanUp - q11EdgeS003G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8187619066801137751330627034256253405195593202439850753550159920182148240133709407401287468661511268638755878861344729972606555906081930237567461441498768032729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) + ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G019082E2AtanUp - q11EdgeS003G019082E2AtanDown)) = N3.frac (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082E2AtanSeries.lo = N3.frac (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fac6354dca8a8a
  have hBridge52 : q11EdgeS003G019082E2AtanSeries.hi = N3.frac (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c91b956dc5d748
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) - ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat))) = q11EdgeS003G019082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanH0) + ((q11EdgeS003G019082E2AtanDown * q11EdgeS003G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G019082E2AtanUp - q11EdgeS003G019082E2AtanDown)) = q11EdgeS003G019082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2646cd4de98f4785 : q11EdgeS003G019082E2AtanShifted.lo = N3.frac (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_313110675770cc27 : q11EdgeS003G019082E2AtanShifted.hi = N3.frac (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanShifted_exact : atanS q11EdgeS003G019082E2AtanReduced = q11EdgeS003G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082E2AtanReduced q11EdgeS003G019082E2AtanRatio q11EdgeS003G019082E2AtanIndex q11EdgeS003G019082E2AtanSeries q11EdgeS003G019082E2AtanShifted
    q11EdgeS003G019082E2AtanIndex_exact q11EdgeS003G019082E2AtanRatio_exact q11EdgeS003G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082E2AtanSeries.lo = N3.frac (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fac6354dca8a8a
  have hBridge9 : q11EdgeS003G019082E2AtanSeries.hi = N3.frac (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c91b956dc5d748
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8187619066801137131197699752044167251147971703616401583594356418728006868618981609372352083155311846900629502852707397590506552956890919231502833992328056847399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G019082E2AtanSeries.lo) = N3.frac (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8187619066941756914779610904318837452411626378682296356886503545672598965380034277376423811019830457051250874702239134084970317234407384302041002253120609010649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G019082E2AtanSeries.hi) = N3.frac (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082E2AtanShifted.lo = N3.frac (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2646cd4de98f4785
  have hBridge21 : q11EdgeS003G019082E2AtanShifted.hi = N3.frac (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_313110675770cc27
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G019082E2AtanSeries.lo) = q11EdgeS003G019082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G019082E2AtanSeries.hi) = q11EdgeS003G019082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe626fd80a16da50 : q11EdgeS003G019082E2AtanPositive.lo = N3.frac (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c67d8901e4777ac8 : q11EdgeS003G019082E2AtanPositive.hi = N3.frac (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E2AtanPositive_exact : atanP q11EdgeS003G019082E2AtanMagnitude = q11EdgeS003G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082E2AtanMagnitude q11EdgeS003G019082E2AtanReduced q11EdgeS003G019082E2AtanShifted q11EdgeS003G019082E2AtanPositive
    q11EdgeS003G019082E2AtanReduced_exact q11EdgeS003G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2AtanMagnitude = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (459555391810380454681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75252383635380454680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082E2AtanShifted.lo = N3.frac (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2646cd4de98f4785
  have hBridge24 : q11EdgeS003G019082E2AtanShifted.hi = N3.frac (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_313110675770cc27
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10269248324477779221050231021050627775305254279414719622510691067552090254935422194263217817185210505440730162718560114601423387993430462469351084738661643621064511174206513801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082E2AtanShifted.hi) = N3.frac (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10269248324464368673437418639537512668859051568708656785670242880344670888781310382504835198833026942343295954672950702721984995311275702805227621276259665102242918981348138359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082E2AtanShifted.lo) = N3.frac (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082E2AtanPositive.lo = N3.frac (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe626fd80a16da50
  have hBridge46 : q11EdgeS003G019082E2AtanPositive.hi = N3.frac (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c67d8901e4777ac8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082E2AtanShifted.hi) = q11EdgeS003G019082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082E2AtanShifted.lo) = q11EdgeS003G019082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082E2AtanValue_exact : atanI q11EdgeS003G019082E2AtanArgument = q11EdgeS003G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082E2AtanArgument q11EdgeS003G019082E2AtanMagnitude q11EdgeS003G019082E2AtanPositive q11EdgeS003G019082E2AtanValue
    q11EdgeS003G019082E2AtanMagnitude_exact q11EdgeS003G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2AtanArgument = N3.frac (459555391810380454681) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (459555391810380454681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459555391810380454681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082E2AtanPositive.lo = N3.frac (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe626fd80a16da50
  have hBridge10 : q11EdgeS003G019082E2AtanPositive.hi = N3.frac (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c67d8901e4777ac8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (961346389041 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10381650893992741078733370353465875532462815130046022092495481206835762463637621122980582844645709525093594422003724167119293503574469437931809355727374724943018649228970819584 rfl
  have hInt13 : (12892124653982717708922737606814770681624178534517206935377091259120526899249279458345388130514676846045946663279292979808805827466301632937752687239953300522420408557939498359 : Int) * 1099511627776 < ((961346389041 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4363337099275429974741042635894044848697048966354963251732004760753272222267235409491107286236325750792574646648870172741725628536471315076908996798969467056981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G019082E2AtanPositive.lo) = N3.frac (961346389041) 1099511627776 := root129_rdn_cert (961346389041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((961346389043 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10381716016916891366110590370706091005275744173340726539649976158829780707020623636482081466383639908720770922945743397718120245239951562491447671070100244777612876039151681535 rfl
  have hInt17 : (12892124653996128256609274928294226643337753310170069374123338766809951192124528699941715922296384691805739321979312568067675065491719364301181246362909982806285592513429594761 : Int) * 1099511627776 ≤ (961346389043 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4363271976351279687363822618653829375884119923060258804577509808759253978884232895989608664498395367165398145706850942142898886870989190517270681456243947222387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G019082E2AtanPositive.hi) = N3.frac (961346389043) 1099511627776 := root129_rup_cert (961346389043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082E2AtanValue.lo = N3.frac (961346389041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082E2AtanValue.hi = N3.frac (961346389043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961346389041 : Int) * 1099511627776 = (961346389041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082E2AtanPositive.lo) = q11EdgeS003G019082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (961346389043 : Int) * 1099511627776 = (961346389043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082E2AtanPositive.hi) = q11EdgeS003G019082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082E2 : EV := ⟨⟨((-405897177281 : Rat) / 1099511627776), ((-405897177279 : Rat) / 1099511627776)⟩, ⟨((-25886315051 : Rat) / 34359738368), ((-828362081631 : Rat) / 1099511627776)⟩, ⟨((961346389041 : Rat) / 1099511627776), ((961346389043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082E2AtU_exact : edge q11EdgeS003G019082E2U q11EdgeS003G019082Y = q11EdgeS003G019082E2 := by
  refine q11Edge082_exact q11EdgeS003G019082E2U q11EdgeS003G019082Y q11EdgeS003G019082E2LogArgument q11EdgeS003G019082E2AtanArgument q11EdgeS003G019082E2LogValue q11EdgeS003G019082E2AtanValue q11EdgeS003G019082E2
    q11EdgeS003G019082E2LogArgument_exact q11EdgeS003G019082E2AtanArgument_exact q11EdgeS003G019082E2LogValue_exact q11EdgeS003G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E2U = N3.frac (459555391810380454681) (1272530280062142845000) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (1272530280062142845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272530280062142844999 rfl
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (459555391810380454681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459555391810380454681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082E2LogValue.lo = N3.frac (-25886315051) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G019082E2LogValue.hi = N3.frac (-828362081631) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-25886315051 : Int) * (34359738368 : Int) = (-25886315051 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) = N3.frac (-25886315051) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-828362081631 : Int) * (1099511627776 : Int) = (-828362081631 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) = N3.frac (-828362081631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082E2AtanValue.lo = N3.frac (961346389041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082E2AtanValue.hi = N3.frac (961346389043) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-25886315051 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-60246053419 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-60246053419) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43723807488292994935643176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (459555391810380454681 : Int) * (-60246053419 : Int) * (43723807488292994935643176960000 : Int) = (-27686398683997655991425034604339 : Int) * 1272530280062142845000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (-27686398683997655991425034604339) (43723807488292994935643176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (961346389041 : Int) * (4372380748829299493564317696 : Int) = (1154525966270719229406796875 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.lo) = N3.frac (1154525966270719229406796875) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43723807488292994935643176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43723807488292994935643176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27686398683997655991425034604339 : Int) * 4372380748829299493564317696 + (1154525966270719229406796875 : Int) * 43723807488292994935643176960000) * (43723807488292994935643176960000 : Int) = (-16141139021290463697357065854339 : Int) * 43723807488292994935643176960000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.lo)) = N3.frac (-16141139021290463697357065854339) (43723807488292994935643176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-828362081631 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1927873709407 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1927873709407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (459555391810380454681 : Int) * (-1927873709407 : Int) * (1399161839625375837940581662720000 : Int) = (-885964757887465436333790726884167 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (-885964757887465436333790726884167) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (961346389043 : Int) * (4372380748829299493564317696 : Int) = (1154525966273121123207890625 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.hi) = N3.frac (1154525966273121123207890625) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-885964757887465436333790726884167 : Int) * 4372380748829299493564317696 + (1154525966273121123207890625 : Int) * 1399161839625375837940581662720000) * (1399161839625375837940581662720000 : Int) = (-516516448680066676907265726884167 : Int) * 1399161839625375837940581662720000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.hi)) = N3.frac (-516516448680066676907265726884167) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43723807488292994935643176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-405897177281 : Int) * 43723807488292994935643176960000 ≤ (-16141139021290463697357065854339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18187837476290877691672643239936 rfl
  have hInt80 : (-16141139021290463697357065854339 : Int) * 1099511627776 < ((-405897177281 : Int)+1) * 43723807488292994935643176960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25535970012002117243970533720063 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.lo))) = N3.frac (-405897177281) 1099511627776 := root129_rdn_cert (-405897177281 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1399161839625375837940581662720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-405897177279 : Int)-1) * 1399161839625375837940581662720000 < (-516516448680066676907265726884167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533226708674016491590704229777407 rfl
  have hInt84 : (-516516448680066676907265726884167 : Int) * 1099511627776 ≤ (-405897177279 : Int) * 1399161839625375837940581662720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865935130951359346349877432942592 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.hi))) = N3.frac (-405897177279) 1099511627776 := root129_rup_cert (-405897177279 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082E2.g.lo = N3.frac (-405897177281) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-405897177281 : Int) * 1099511627776 = (-405897177281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.lo))) = q11EdgeS003G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082E2.g.hi = N3.frac (-405897177279) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-405897177279 : Int) * 1099511627776 = (-405897177279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E2AtanValue.hi))) = q11EdgeS003G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082E2.l.lo = N3.frac (-25886315051) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-25886315051 : Int) * 34359738368 = (-25886315051 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.lo) = q11EdgeS003G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082E2.l.hi = N3.frac (-828362081631) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-828362081631 : Int) * 1099511627776 = (-828362081631 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E2LogValue.hi) = q11EdgeS003G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082E2.a.lo = N3.frac (961346389041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (961346389041 : Int) * 1099511627776 = (961346389041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082E2AtanValue.lo = q11EdgeS003G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082E2.a.hi = N3.frac (961346389043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (961346389043 : Int) * 1099511627776 = (961346389043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082E2AtanValue.hi = q11EdgeS003G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082E2_exact : edge (q11EdgeS003G019082X - 2) q11EdgeS003G019082Y = q11EdgeS003G019082E2 := by
  rw [q11EdgeS003G019082E2U_exact]
  exact q11EdgeS003G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
