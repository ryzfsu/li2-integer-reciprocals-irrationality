/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082F03U : Rat := ((2153749604729281422069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082F03LogArgument : Rat := ((4789316199574729504553338863926982920240761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082F03AtanArgument : Rat := ((2153749604729281422069 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082F03U_exact : q11EdgeS004G032082X + frequencyEdge 3 = q11EdgeS004G032082F03U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 2 + (7 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (2153749604729281422069 : Int) * 404445669809923405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G032082X + frequencyEdge 3) = N3.frac (2153749604729281422069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082F03U = N3.frac (2153749604729281422069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2153749604729281422069 : Int) * 404445669809923405000 = (2153749604729281422069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X + frequencyEdge 3) = q11EdgeS004G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082F03LogArgument_exact : q11EdgeS004G032082F03U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082F03LogArgument := by
  have hBridge1 : q11EdgeS004G032082F03U = N3.frac (2153749604729281422069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2153749604729281422069 : Int) * (2153749604729281422069 : Int) * (163576299827997588403941811966794025000000 : Int) = (4638637359871535964503182613926982920240761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082F03U * q11EdgeS004G032082F03U) = N3.frac (4638637359871535964503182613926982920240761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03U ^ 2) = (q11EdgeS004G032082F03U * q11EdgeS004G032082F03U) := pow_two q11EdgeS004G032082F03U
  have hBridge8 : (q11EdgeS004G032082F03U ^ 2) = N3.frac (4638637359871535964503182613926982920240761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4638637359871535964503182613926982920240761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082F03U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082F03LogArgument = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 = (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082F03U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082F03AtanArgument_exact : q11EdgeS004G032082F03U / q11EdgeS004G032082Y = q11EdgeS004G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G032082F03U = N3.frac (2153749604729281422069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2153749604729281422069 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (2153749604729281422069 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082F03U / q11EdgeS004G032082Y) = N3.frac (2153749604729281422069) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082F03AtanArgument = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2153749604729281422069 : Int) * 388173723612500000000 = (2153749604729281422069 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082F03U / q11EdgeS004G032082Y) = q11EdgeS004G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082F03LogK : Int := 5
def q11EdgeS004G032082F03LogDown : Rat := ((1006011578401 : Rat) / 1099511627776)
def q11EdgeS004G032082F03LogUp : Rat := ((503005789201 : Rat) / 549755813888)
def q11EdgeS004G032082F03LogY : Rat := ((-93500049375 : Rat) / 2105523206177)
theorem q11EdgeS004G032082F03LogK_exact : logRed q11EdgeS004G032082F03LogArgument = q11EdgeS004G032082F03LogK := by
  have hBridge1 : q11EdgeS004G032082F03LogArgument = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (34076595055999060113734167852765444320841 : Int) * 4789316199574729504553338863926982920240761 + (-997721484711751866233078693431624457541594 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082F03LogArgument.num = (4789316199574729504553338863926982920240761 : Int) ∧ q11EdgeS004G032082F03LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (34076595055999060113734167852765444320841) (-997721484711751866233078693431624457541594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4789316199574729504553338863926982920240761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4789316199574729504553338863926982920240761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4789316199574729504553338863926982920240761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4789316199574729504553338863926982920240761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082F03LogArgument / pow2z (5 : Int)) = N3.frac (4789316199574729504553338863926982920240761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5234441594495922828926137982937408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234441594495922828926137982937408799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4789316199574729504553338863926982920240761 : Int) * 3 ≤ (4 : Int) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6569817779259502802044535339968686439277717 rfl
  have hBridge42 : (q11EdgeS004G032082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5234441594495922828926137982937408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234441594495922828926137982937408799999999 rfl
  have hInt45 : (2 : Int) * 5234441594495922828926137982937408800000000 ≤ (4789316199574729504553338863926982920240761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3899065409732342855807740625906131160722283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4789316199574729504553338863926982920240761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G032082F03LogDown_exact : rdn (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK) = q11EdgeS004G032082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogArgument = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4789316199574729504553338863926982920240761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK) = N3.frac (4789316199574729504553338863926982920240761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5234441594495922828926137982937408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1006011578401 : Int) * 5234441594495922828926137982937408800000000 ≤ (4789316199574729504553338863926982920240761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1686397419262446032098524965481776134977536 rfl
  have hInt18 : (4789316199574729504553338863926982920240761 : Int) * 1099511627776 < ((1006011578401 : Int)+1) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3548044175233476796827613017455632665022463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK)) = N3.frac (1006011578401) 1099511627776 := root129_rdn_cert (1006011578401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F03LogDown = N3.frac (1006011578401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006011578401 : Int) * 1099511627776 = (1006011578401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK)) = q11EdgeS004G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F03LogUp_exact : rup (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK) = q11EdgeS004G032082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogArgument = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4789316199574729504553338863926982920240761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (4789316199574729504553338863926982920240761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK) = N3.frac (4789316199574729504553338863926982920240761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5234441594495922828926137982937408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1006011578402 : Int)-1) * 5234441594495922828926137982937408800000000 < (4789316199574729504553338863926982920240761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1686397419262446032098524965481776134977535 rfl
  have hInt18 : (4789316199574729504553338863926982920240761 : Int) * 1099511627776 ≤ (1006011578402 : Int) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3548044175233476796827613017455632665022464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK)) = N3.frac (1006011578402) 1099511627776 := root129_rup_cert (1006011578402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F03LogUp = N3.frac (503005789201) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006011578402 : Int) * 549755813888 = (503005789201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082F03LogArgument / pow2z q11EdgeS004G032082F03LogK)) = q11EdgeS004G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F03LogY_exact : logCoordinate q11EdgeS004G032082F03LogDown = q11EdgeS004G032082F03LogY := by
  have hBridge1 : q11EdgeS004G032082F03LogDown = N3.frac (1006011578401) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1006011578401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-93500049375 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082F03LogDown - (1 : Rat)) = N3.frac (-93500049375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1006011578401 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2105523206177 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082F03LogDown + (1 : Rat)) = N3.frac (2105523206177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-93500049375 : Int) * 1099511627776 * (2105523206177 : Int) = (-93500049375 : Int) * 1099511627776 * (2105523206177 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082F03LogDown - (1 : Rat)) / (q11EdgeS004G032082F03LogDown + (1 : Rat))) = N3.frac (-93500049375) (2105523206177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082F03LogDown = ((q11EdgeS004G032082F03LogDown - (1 : Rat)) / (q11EdgeS004G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082F03LogDown = N3.frac (-93500049375) (2105523206177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt23 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-93500049375 : Int) * 2105523206177 = (-93500049375 : Int) * 2105523206177 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082F03LogDown = q11EdgeS004G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082F03LogH0 : Rat := ((131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348 : Rat) / 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973)
def q11EdgeS004G032082F03LogH1 : Rat := ((29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237 : Rat) / 89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711)
def q11EdgeS004G032082F03LogH2 : Rat := ((6718358238128167413859757444213901741594530529593644363611800697668042796128 : Rat) / 33544469181754536576956642685369837196587652387561430920431758549566864371265)
def q11EdgeS004G032082F03LogH3 : Rat := ((216520730508567241031982508736797219191394955668151 : Rat) / 1513320289211923386796480438637923429374125219364557)
def q11EdgeS004G032082F03LogH4 : Rat := ((48844188022346757101524244 : Rat) / 438889569203237491444577571)
def q11EdgeS004G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F03LogP1 : Rat := ((8742259233127437890625 : Rat) / 4433227971749873650955329)
def q11EdgeS004G032082F03LogP2 : Rat := ((76427096499201938440917141197216949462890625 : Rat) / 19653510249505498529824421281011992589274353498241)
def q11EdgeS004G032082F03LogP3 : Rat := ((668145490031269831431057119650156132010628572435438632965087890625 : Rat) / 87128491381180614485601669312648927783344551656003716676446126102771076289)
def q11EdgeS004G032082F03LogP4 : Rat := ((5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625 : Rat) / 386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081)
def q11EdgeS004G032082F03LogP5 : Rat := ((51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625 : Rat) / 1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649)
def q11EdgeS004G032082F03LogP6 : Rat := ((446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625 : Rat) / 7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521)
theorem q11EdgeS004G032082F03LogH6_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 6 0 = q11EdgeS004G032082F03LogH6 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082F03LogH5_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 5 1 = q11EdgeS004G032082F03LogH5 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4433227971749873650955329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH6)) = q11EdgeS004G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 5 0 q11EdgeS004G032082F03LogH6 q11EdgeS004G032082F03LogH5 q11EdgeS004G032082F03LogH6_exact hBridge32
theorem q11EdgeS004G032082F03LogH4_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 4 2 = q11EdgeS004G032082F03LogH4 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH4 = N3.frac (48844188022346757101524244) (438889569203237491444577571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48765507689248610160508619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (1 : Int) * (48765507689248610160508619 : Int) = (8742259233127437890625 : Int) * 4433227971749873650955329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH5) = N3.frac (8742259233127437890625) (48765507689248610160508619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48765507689248610160508619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438889569203237491444577571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48765507689248610160508619 + (8742259233127437890625 : Int) * 9) * (438889569203237491444577571 : Int) = (48844188022346757101524244 : Int) * 9 * 48765507689248610160508619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH5)) = N3.frac (48844188022346757101524244) (438889569203237491444577571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438889569203237491444577571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438889569203237491444577571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48844188022346757101524244 : Int) * 438889569203237491444577571 = (48844188022346757101524244 : Int) * 438889569203237491444577571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH5)) = q11EdgeS004G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 4 1 q11EdgeS004G032082F03LogH5 q11EdgeS004G032082F03LogH4 q11EdgeS004G032082F03LogH5_exact hBridge32
theorem q11EdgeS004G032082F03LogH3_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 3 3 = q11EdgeS004G032082F03LogH3 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH3 = N3.frac (216520730508567241031982508736797219191394955668151) (1513320289211923386796480438637923429374125219364557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH4 = N3.frac (48844188022346757101524244) (438889569203237491444577571) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (438889569203237491444577571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216188612744560483828068634091131918482017888480651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (48844188022346757101524244 : Int) * (216188612744560483828068634091131918482017888480651 : Int) = (47445394858108171987696377952185815625295312500 : Int) * 4433227971749873650955329 * 438889569203237491444577571 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH4) = N3.frac (47445394858108171987696377952185815625295312500) (216188612744560483828068634091131918482017888480651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216188612744560483828068634091131918482017888480651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1513320289211923386796480438637923429374125219364557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216188612744560483828068634091131918482017888480651 + (47445394858108171987696377952185815625295312500 : Int) * 7) * (1513320289211923386796480438637923429374125219364557 : Int) = (216520730508567241031982508736797219191394955668151 : Int) * 7 * 216188612744560483828068634091131918482017888480651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH4)) = N3.frac (216520730508567241031982508736797219191394955668151) (1513320289211923386796480438637923429374125219364557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1513320289211923386796480438637923429374125219364557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1513320289211923386796480438637923429374125219364557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216520730508567241031982508736797219191394955668151 : Int) * 1513320289211923386796480438637923429374125219364557 = (216520730508567241031982508736797219191394955668151 : Int) * 1513320289211923386796480438637923429374125219364557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH4)) = q11EdgeS004G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 3 2 q11EdgeS004G032082F03LogH4 q11EdgeS004G032082F03LogH3 q11EdgeS004G032082F03LogH4_exact hBridge32
theorem q11EdgeS004G032082F03LogH2_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 2 4 = q11EdgeS004G032082F03LogH2 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH2 = N3.frac (6718358238128167413859757444213901741594530529593644363611800697668042796128) (33544469181754536576956642685369837196587652387561430920431758549566864371265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH3 = N3.frac (216520730508567241031982508736797219191394955668151) (1513320289211923386796480438637923429374125219364557) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1513320289211923386796480438637923429374125219364557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6708893836350907315391328537073967439317530477512286184086351709913372874253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (216520730508567241031982508736797219191394955668151 : Int) * (6708893836350907315391328537073967439317530477512286184086351709913372874253 : Int) = (1892880355452019693685781427986860455400010416271635905089797550933984375 : Int) * 4433227971749873650955329 * 1513320289211923386796480438637923429374125219364557 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH3) = N3.frac (1892880355452019693685781427986860455400010416271635905089797550933984375) (6708893836350907315391328537073967439317530477512286184086351709913372874253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6708893836350907315391328537073967439317530477512286184086351709913372874253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33544469181754536576956642685369837196587652387561430920431758549566864371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6708893836350907315391328537073967439317530477512286184086351709913372874253 + (1892880355452019693685781427986860455400010416271635905089797550933984375 : Int) * 5) * (33544469181754536576956642685369837196587652387561430920431758549566864371265 : Int) = (6718358238128167413859757444213901741594530529593644363611800697668042796128 : Int) * 5 * 6708893836350907315391328537073967439317530477512286184086351709913372874253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH3)) = N3.frac (6718358238128167413859757444213901741594530529593644363611800697668042796128) (33544469181754536576956642685369837196587652387561430920431758549566864371265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33544469181754536576956642685369837196587652387561430920431758549566864371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33544469181754536576956642685369837196587652387561430920431758549566864371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6718358238128167413859757444213901741594530529593644363611800697668042796128 : Int) * 33544469181754536576956642685369837196587652387561430920431758549566864371265 = (6718358238128167413859757444213901741594530529593644363611800697668042796128 : Int) * 33544469181754536576956642685369837196587652387561430920431758549566864371265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH3)) = q11EdgeS004G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 2 3 q11EdgeS004G032082F03LogH3 q11EdgeS004G032082F03LogH2 q11EdgeS004G032082F03LogH3_exact hBridge32
theorem q11EdgeS004G032082F03LogH1_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 1 5 = q11EdgeS004G032082F03LogH1 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH1 = N3.frac (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237) (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH2 = N3.frac (6718358238128167413859757444213901741594530529593644363611800697668042796128) (33544469181754536576956642685369837196587652387561430920431758549566864371265) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33544469181754536576956642685369837196587652387561430920431758549566864371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (6718358238128167413859757444213901741594530529593644363611800697668042796128 : Int) * (29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237 : Int) = (11746725867746751522703068357487722761134865082778047594126450410609879418151572676046955847500000 : Int) * 4433227971749873650955329 * 33544469181754536576956642685369837196587652387561430920431758549566864371265 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH2) = N3.frac (11746725867746751522703068357487722761134865082778047594126450410609879418151572676046955847500000) (29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237 + (11746725867746751522703068357487722761134865082778047594126450410609879418151572676046955847500000 : Int) * 3) * (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 : Int) = (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237 : Int) * 3 * 29742055814811161596757514870598295591076020047248979935442627513988381932944577724369920728037244237 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH2)) = N3.frac (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237) (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237 : Int) * 89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 = (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237 : Int) * 89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH2)) = q11EdgeS004G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 1 4 q11EdgeS004G032082F03LogH2 q11EdgeS004G032082F03LogH1 q11EdgeS004G032082F03LogH2_exact hBridge32
theorem q11EdgeS004G032082F03LogH0_exact : hsum (q11EdgeS004G032082F03LogY ^ 2) 0 6 = q11EdgeS004G032082F03LogH0 := by
  have hBridge1 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt2 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge6 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge8 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F03LogH0 = N3.frac (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348) (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F03LogH1 = N3.frac (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237) (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711) := rfl
  have hInt19 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8742259233127437890625 : Int) * (29777295992414401851325624075670758759359424642497314078225006865220211571199032442398061595579744237 : Int) * (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) = (86773613609084486112237762579274604608113584041575291743572317652438964101852661896323605447253293943340431550180093359375 : Int) * 4433227971749873650955329 * 89226167444433484790272544611794886773228060141746939806327882541965145798833733173109762184111732711 := rfl
  have hBridge23 : ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH1) = N3.frac (86773613609084486112237762579274604608113584041575291743572317652438964101852661896323605447253293943340431550180093359375) (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 + (86773613609084486112237762579274604608113584041575291743572317652438964101852661896323605447253293943340431550180093359375 : Int) * 1) * (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) = (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348 : Int) * 1 * 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH1)) = N3.frac (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348) (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348 : Int) * 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 = (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348 : Int) * 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F03LogY ^ 2) * q11EdgeS004G032082F03LogH1)) = q11EdgeS004G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 0 5 q11EdgeS004G032082F03LogH1 q11EdgeS004G032082F03LogH0 q11EdgeS004G032082F03LogH1_exact hBridge32
theorem q11EdgeS004G032082F03LogP0_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F03LogP0 := by
  have hBridge1 : q11EdgeS004G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082F03LogP1_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F03LogP1 := by
  have hBridge1 : q11EdgeS004G032082F03LogP1 = N3.frac (8742259233127437890625) (4433227971749873650955329) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8742259233127437890625 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 1 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP0 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8742259233127437890625 : Int) * 4433227971749873650955329 = (8742259233127437890625 : Int) * 4433227971749873650955329 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP0 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 0 q11EdgeS004G032082F03LogP0 q11EdgeS004G032082F03LogP1 q11EdgeS004G032082F03LogP0_exact hBridge19
theorem q11EdgeS004G032082F03LogP2_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F03LogP2 := by
  have hBridge1 : q11EdgeS004G032082F03LogP2 = N3.frac (76427096499201938440917141197216949462890625) (19653510249505498529824421281011992589274353498241) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP1 = N3.frac (8742259233127437890625) (4433227971749873650955329) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19653510249505498529824421281011992589274353498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8742259233127437890625 : Int) * (8742259233127437890625 : Int) * (19653510249505498529824421281011992589274353498241 : Int) = (76427096499201938440917141197216949462890625 : Int) * 4433227971749873650955329 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP1 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (76427096499201938440917141197216949462890625) (19653510249505498529824421281011992589274353498241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19653510249505498529824421281011992589274353498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19653510249505498529824421281011992589274353498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76427096499201938440917141197216949462890625 : Int) * 19653510249505498529824421281011992589274353498241 = (76427096499201938440917141197216949462890625 : Int) * 19653510249505498529824421281011992589274353498241 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP1 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 1 q11EdgeS004G032082F03LogP1 q11EdgeS004G032082F03LogP2 q11EdgeS004G032082F03LogP1_exact hBridge19
theorem q11EdgeS004G032082F03LogP3_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F03LogP3 := by
  have hBridge1 : q11EdgeS004G032082F03LogP3 = N3.frac (668145490031269831431057119650156132010628572435438632965087890625) (87128491381180614485601669312648927783344551656003716676446126102771076289) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP2 = N3.frac (76427096499201938440917141197216949462890625) (19653510249505498529824421281011992589274353498241) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (19653510249505498529824421281011992589274353498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87128491381180614485601669312648927783344551656003716676446126102771076289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76427096499201938440917141197216949462890625 : Int) * (8742259233127437890625 : Int) * (87128491381180614485601669312648927783344551656003716676446126102771076289 : Int) = (668145490031269831431057119650156132010628572435438632965087890625 : Int) * 19653510249505498529824421281011992589274353498241 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP2 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (668145490031269831431057119650156132010628572435438632965087890625) (87128491381180614485601669312648927783344551656003716676446126102771076289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87128491381180614485601669312648927783344551656003716676446126102771076289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87128491381180614485601669312648927783344551656003716676446126102771076289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668145490031269831431057119650156132010628572435438632965087890625 : Int) * 87128491381180614485601669312648927783344551656003716676446126102771076289 = (668145490031269831431057119650156132010628572435438632965087890625 : Int) * 87128491381180614485601669312648927783344551656003716676446126102771076289 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP2 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 2 q11EdgeS004G032082F03LogP2 q11EdgeS004G032082F03LogP3 q11EdgeS004G032082F03LogP2_exact hBridge19
theorem q11EdgeS004G032082F03LogP4_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F03LogP4 := by
  have hBridge1 : q11EdgeS004G032082F03LogP4 = N3.frac (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625) (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP3 = N3.frac (668145490031269831431057119650156132010628572435438632965087890625) (87128491381180614485601669312648927783344551656003716676446126102771076289) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (87128491381180614485601669312648927783344551656003716676446126102771076289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668145490031269831431057119650156132010628572435438632965087890625 : Int) * (8742259233127437890625 : Int) * (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 : Int) = (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625 : Int) * 87128491381180614485601669312648927783344551656003716676446126102771076289 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP3 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625) (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625 : Int) * 386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 = (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625 : Int) * 386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP3 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 3 q11EdgeS004G032082F03LogP3 q11EdgeS004G032082F03LogP4 q11EdgeS004G032082F03LogP3_exact hBridge19
theorem q11EdgeS004G032082F03LogP5_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F03LogP5 := by
  have hBridge1 : q11EdgeS004G032082F03LogP5 = N3.frac (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625) (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP4 = N3.frac (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625) (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5841101079298325194422704699819736419403588626922666230795465096854604780673980712890625 : Int) * (8742259233127437890625 : Int) * (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 : Int) = (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625 : Int) * 386260465127417683074772920397380462221766494120116622538215941740108856272007502913895074390094081 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP4 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625) (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625 : Int) * 1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 = (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625 : Int) * 1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP4 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 4 q11EdgeS004G032082F03LogP4 q11EdgeS004G032082F03LogP5 q11EdgeS004G032082F03LogP4_exact hBridge19
theorem q11EdgeS004G032082F03LogP6_exact : (q11EdgeS004G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F03LogP6 := by
  have hBridge1 : q11EdgeS004G032082F03LogP6 = N3.frac (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625) (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521) := rfl
  have hBridge2 : q11EdgeS004G032082F03LogP5 = N3.frac (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625) (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649) := rfl
  have hBridge3 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hInt4 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge8 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge10 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge9.trans hBridge8
  have hInt11 : (1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51064419842126426192851599684704106649709684054080754888319228346959901390172010005699121393263339996337890625 : Int) * (8742259233127437890625 : Int) * (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 : Int) = (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625 : Int) * 1712380698383984696811896832150557500744126903679140274805881282590038139823536523096395760936199636111889490884879838307649 * 4433227971749873650955329 := rfl
  have hBridge15 : (q11EdgeS004G032082F03LogP5 * (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625) (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625 : Int) * 7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 = (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625 : Int) * 7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 := rfl
  have hBridge19 : (q11EdgeS004G032082F03LogP5 * (q11EdgeS004G032082F03LogY ^ 2)) = q11EdgeS004G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03LogY ^ 2) 5 q11EdgeS004G032082F03LogP5 q11EdgeS004G032082F03LogP6 q11EdgeS004G032082F03LogP5_exact hBridge19
def q11EdgeS004G032082F03LogPositive : QI := ⟨((3712900548737 : Rat) / 1099511627776), ((3712900548739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F03LogPositive_exact : logPos q11EdgeS004G032082F03LogArgument q11EdgeS004G032082F03LogK = q11EdgeS004G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082F03LogArgument q11EdgeS004G032082F03LogK q11EdgeS004G032082F03LogDown q11EdgeS004G032082F03LogUp q11EdgeS004G032082F03LogY q11EdgeS004G032082F03LogH0 q11EdgeS004G032082F03LogP6 q11EdgeS004G032082F03LogPositive
    q11EdgeS004G032082F03LogDown_exact q11EdgeS004G032082F03LogUp_exact q11EdgeS004G032082F03LogY_exact q11EdgeS004G032082F03LogH0_exact q11EdgeS004G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03LogDown = N3.frac (1006011578401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082F03LogUp = N3.frac (503005789201) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082F03LogY = N3.frac (-93500049375) (2105523206177) := rfl
  have hBridge7 : q11EdgeS004G032082F03LogH0 = N3.frac (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348) (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973) := rfl
  have hBridge8 : q11EdgeS004G032082F03LogP6 = N3.frac (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625) (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1006011578401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006011578400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2105523206177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105523206176 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-93500049375 : Int) * 1 < (0 : Int) * 2105523206177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93500049374 rfl
  have hBridge16 : q11EdgeS004G032082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082F03LogY) = N3.frac (93500049375) (2105523206177) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93500049375) (2105523206177))
  have hInt18 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-93500049375 : Int) * (131940087389175906140628293838172202161905885167335376451796431077085375730514164940318797197534625274558831229685927643048348 : Int) * (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) = (-12336404685429762064709111167391109161890682007248937835427178613156267061893501116056701466210099091443373651317926200367697913512182500 : Int) * 2105523206177 * 131853313775566821654516056075592927557297771583293801160052858759432936766412312278422473592087371980615490798135747549688973 := rfl
  have hBridge22 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0) = N3.frac (-12336404685429762064709111167391109161890682007248937835427178613156267061893501116056701466210099091443373651317926200367697913512182500) (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12336404685429762064709111167391109161890682007248937835427178613156267061893501116056701466210099091443373651317926200367697913512182500 : Int) * (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) = (-24672809370859524129418222334782218323781364014497875670854357226312534123787002232113402932420198182886747302635852400735395827024365000 : Int) * 1 * 277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) = N3.frac (-24672809370859524129418222334782218323781364014497875670854357226312534123787002232113402932420198182886747302635852400735395827024365000) (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15983814145582915887376078596435525893105930554187163981900769978117959391930437480364373584770493251733822795819407296555223610698898301166541778359184924365217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93500049375 : Int) * (446418395849125693688419923211011122548916788620014388654505907694020585321165065395113052681286948342176401638425886631011962890625 : Int) * (15983814145582915887376078596435525893105930554187163981900769978117959391930437480364373584770493251733822795819407296555223610698898301166541778359184924365217 : Int) = (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 2105523206177 * 7591374010360464622465090208205097752911505194743423579455520854779091045855012231695173451230272287422162280811111883253048699650906949599458011521 := rfl
  have hBridge32 : ((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) = N3.frac (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375) (15983814145582915887376078596435525893105930554187163981900769978117959391930437480364373584770493251733822795819407296555223610698898301166541778359184924365217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2105523206177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-93500049375 : Int) * (-93500049375 : Int) * (4433227971749873650955329 : Int) = (8742259233127437890625 : Int) * 2105523206177 * 2105523206177 := rfl
  have hBridge37 : (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) = N3.frac (8742259233127437890625) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082F03LogY ^ 2) = (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogY) := pow_two q11EdgeS004G032082F03LogY
  have hBridge39 : (q11EdgeS004G032082F03LogY ^ 2) = N3.frac (8742259233127437890625) (4433227971749873650955329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4433227971749873650955329 - (8742259233127437890625 : Int) * 1) * (4433227971749873650955329 : Int) = (4424485712516746213064704 : Int) * 1 * 4433227971749873650955329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2)) = N3.frac (4424485712516746213064704) (4433227971749873650955329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15983814145582915887376078596435525893105930554187163981900769978117959391930437480364373584770493251733822795819407296555223610698898301166541778359184924365217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4433227971749873650955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15952294303227581416606134074972027657991796660841476283787767064257616147733756516710206610613117198876116532275197873568230931496061378965722537909077348974592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4424485712516746213064704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 4433227971749873650955329 * (15952294303227581416606134074972027657991796660841476283787767064257616147733756516710206610613117198876116532275197873568230931496061378965722537909077348974592 : Int) = (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 15983814145582915887376078596435525893105930554187163981900769978117959391930437480364373584770493251733822795819407296555223610698898301166541778359184924365217 * (4424485712516746213064704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))) = N3.frac (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375) (15952294303227581416606134074972027657991796660841476283787767064257616147733756516710206610613117198876116532275197873568230931496061378965722537909077348974592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15952294303227581416606134074972027657991796660841476283787767064257616147733756516710206610613117198876116532275197873568230931496061378965722537909077348974592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * (7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 : Int) = (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 1 * 15952294303227581416606134074972027657991796660841476283787767064257616147733756516710206610613117198876116532275197873568230931496061378965722537909077348974592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2)))) = N3.frac (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375) (7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G032082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G032082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((503005789201 : Int) * 1099511627776 - (1006011578401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1006011578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1006011578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1006011578401 : Int) = (1 : Int) * 1099511627776 * (1006011578401 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) / q11EdgeS004G032082F03LogDown) = N3.frac (1) (1006011578401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24672809370859524129418222334782218323781364014497875670854357226312534123787002232113402932420198182886747302635852400735395827024365000 : Int) * 7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 - (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221) * (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) = (-54582246274508630452885520492256294874123849344430028708305821386517651733249736792833714058343071508893758981223743990188333444209375300778815471696867051401875 : Int) * 277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 * 7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) = N3.frac (-54582246274508630452885520492256294874123849344430028708305821386517651733249736792833714058343071508893758981223743990188333444209375300778815471696867051401875) (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-54582246274508630452885520492256294874123849344430028708305821386517651733249736792833714058343071508893758981223743990188333444209375300778815471696867051401875 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) * (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Int) = (197786870863565575593149287110144846141899967597079603160547385426560948827126393934373984865242553382560010746604512679748227315746971658771939406696786502059853957248818491357 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogK : Rat) * L2.lo)) = N3.frac (197786870863565575593149287110144846141899967597079603160547385426560948827126393934373984865242553382560010746604512679748227315746971658771939406696786502059853957248818491357) (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24672809370859524129418222334782218323781364014497875670854357226312534123787002232113402932420198182886747302635852400735395827024365000 : Int) * 7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 + (41740142053801547410448388685963248501997895588737783452406742185620117119795333846968174309407305808536567948152651297277770936489105224609375 : Int) * 277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221) * (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) = (-54582246274508624024903644206817993665071991706089759400629900720899000062611440207335677609861659075794915332498649475556869428701075520002091252374662461558125 : Int) * 277620211965793455335522198199607541106747300898354165828684017109955775762831354673992230493342917510539562879123219875297798050102386221 * 7976147151613790708303067037486013828995898330420738141893883532128808073866878258355103305306558599438058266137598936784115465748030689482861268954538674487296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) = N3.frac (-54582246274508624024903644206817993665071991706089759400629900720899000062611440207335677609861659075794915332498649475556869428701075520002091252374662461558125) (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1006011578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54582246274508624024903644206817993665071991706089759400629900720899000062611440207335677609861659075794915332498649475556869428701075520002091252374662461558125 : Int) * 1006011578401 + (1 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) * (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) = (-54582246273898130722579588777003258536317127337916470285855013008919706063402395986966950508069314309470690422971100978722324875475541444668458065420035375009133 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 * 1006011578401 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) / q11EdgeS004G032082F03LogDown)) = N3.frac (-54582246273898130722579588777003258536317127337916470285855013008919706063402395986966950508069314309470690422971100978722324875475541444668458065420035375009133) (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54582246273898130722579588777003258536317127337916470285855013008919706063402395986966950508069314309470690422971100978722324875475541444668458065420035375009133 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792) * (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Int) = (197786870863623797384738713948888470424784889893217000330291326660654608214188131563857813854148698986587738191329136176018374734836938379998845406890365555160787374430548512803 : Int) * 614163330674261884539336161886423064832684171442396836925829031973918221687749625893342954508605012156730486492595118132376890862598363090180317709499477935521792 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) / q11EdgeS004G032082F03LogDown)) + ((q11EdgeS004G032082F03LogK : Rat) * L2.hi)) = N3.frac (197786870863623797384738713948888470424784889893217000330291326660654608214188131563857813854148698986587738191329136176018374734836938379998845406890365555160787374430548512803) (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3712900548737 : Int) * 58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 ≤ (197786870863565575593149287110144846141899967597079603160547385426560948827126393934373984865242553382560010746604512679748227315746971658771939406696786502059853957248818491357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39208565408848881699843046545456064858059171223465900474458372699451392499331374297179562237041542376721622409722992782408978921431772290631303872620027525083534084703657132032 rfl
  have hInt115 : (197786870863565575593149287110144846141899967597079603160547385426560948827126393934373984865242553382560010746604512679748227315746971658771939406696786502059853957248818491357 : Int) * 1099511627776 < ((3712900548737 : Int)+1) * 58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19362614045407355763091081442064445322670138949797347675969353280727270915409152464194239424316815258464619359361472066336070637455553290936490708745508014116465915296342867967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogK : Rat) * L2.lo))) = N3.frac (3712900548737) 1099511627776 := root129_rdn_cert (3712900548737 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3712900548739 : Int)-1) * 58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 < (197786870863623797384738713948888470424784889893217000330291326660654608214188131563857813854148698986587738191329136176018374734836938379998845406890365555160787374430548512803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44652922797118373974773116574497165790634940503178855736036347428026303885387229797218159350276529328775225093364581332758495608409474830046985069598533936361596372562506416127 rfl
  have hInt119 : (197786870863623797384738713948888470424784889893217000330291326660654608214188131563857813854148698986587738191329136176018374734836938379998845406890365555160787374430548512803 : Int) * 1099511627776 ≤ (3712900548739 : Int) * 58571179454256237462934127987520510180729310173263248150427725980178663414740526761373801661358357635186241769084464848745049558887325581567794581365535539200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13918256657137863488161011413023344390094369670084392414391378552152359529353296964155642311081828306411016675719883515986553950477850751520809511767001602838403627437493583872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) / q11EdgeS004G032082F03LogDown)) + ((q11EdgeS004G032082F03LogK : Rat) * L2.hi))) = N3.frac (3712900548739) 1099511627776 := root129_rup_cert (3712900548739 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082F03LogPositive.lo = N3.frac (3712900548737) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082F03LogPositive.hi = N3.frac (3712900548739) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3712900548737 : Int) * 1099511627776 = (3712900548737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogK : Rat) * L2.lo))) = q11EdgeS004G032082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3712900548739 : Int) * 1099511627776 = (3712900548739 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082F03LogY * q11EdgeS004G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F03LogY) * q11EdgeS004G032082F03LogP6) / ((1 : Rat) - (q11EdgeS004G032082F03LogY ^ 2))))) + ((q11EdgeS004G032082F03LogUp - q11EdgeS004G032082F03LogDown) / q11EdgeS004G032082F03LogDown)) + ((q11EdgeS004G032082F03LogK : Rat) * L2.hi))) = q11EdgeS004G032082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082F03LogValue : QI := ⟨((3712900548737 : Rat) / 1099511627776), ((3712900548739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F03LogValue_exact : logI q11EdgeS004G032082F03LogArgument = q11EdgeS004G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082F03LogArgument q11EdgeS004G032082F03LogK q11EdgeS004G032082F03LogPositive q11EdgeS004G032082F03LogValue q11EdgeS004G032082F03LogK_exact q11EdgeS004G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03LogArgument = N3.frac (4789316199574729504553338863926982920240761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (4789316199574729504553338863926982920240761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4789316199574729504553338863926982920240760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F03LogPositive.lo = N3.frac (3712900548737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082F03LogPositive.hi = N3.frac (3712900548739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082F03LogValue.lo = N3.frac (3712900548737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082F03LogValue.hi = N3.frac (3712900548739) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3712900548737 : Int) * 1099511627776 = (3712900548737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082F03LogPositive.lo = q11EdgeS004G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3712900548739 : Int) * 1099511627776 = (3712900548739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082F03LogPositive.hi = q11EdgeS004G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082F03AtanMagnitude : Rat := ((2153749604729281422069 : Rat) / 388173723612500000000)
def q11EdgeS004G032082F03AtanReduced : Rat := ((388173723612500000000 : Rat) / 2153749604729281422069)
def q11EdgeS004G032082F03AtanRatio : Rat := ((-601054710279281422069 : Rat) / 9003172142529625688276)
def q11EdgeS004G032082F03AtanDown : Rat := ((-73403755079 : Rat) / 1099511627776)
def q11EdgeS004G032082F03AtanUp : Rat := ((-36701877539 : Rat) / 549755813888)
def q11EdgeS004G032082F03AtanIndex : Nat := 1
theorem q11EdgeS004G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082F03AtanArgument = q11EdgeS004G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082F03AtanArgument = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (2153749604729281422069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2153749604729281422069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082F03AtanMagnitude = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2153749604729281422069 : Int) * 388173723612500000000 = (2153749604729281422069 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082F03AtanArgument = q11EdgeS004G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082F03AtanMagnitude = q11EdgeS004G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G032082F03AtanMagnitude = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (2153749604729281422069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1765575881116781422068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (2153749604729281422069 : Int) = (388173723612500000000 : Int) * 1 * (2153749604729281422069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082F03AtanMagnitude) = N3.frac (388173723612500000000) (2153749604729281422069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082F03AtanReduced = N3.frac (388173723612500000000) (2153749604729281422069) := rfl
  have hInt14 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 2153749604729281422069 = (388173723612500000000 : Int) * 2153749604729281422069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082F03AtanMagnitude) = q11EdgeS004G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082F03AtanIndex_exact : atIdx q11EdgeS004G032082F03AtanReduced = q11EdgeS004G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G032082F03AtanReduced = N3.frac (388173723612500000000) (2153749604729281422069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2153749604729281422069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153749604729281422068 rfl
  have hInt12 : (1 : Int) * 2153749604729281422069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951640184170718577931 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2153749604729281422069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153749604729281422068 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (388173723612500000000 : Int) * 8 < (3 : Int) * 2153749604729281422069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3355859025287844266206 rfl
  have hBridge25 : q11EdgeS004G032082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G032082F03AtanIndex]
theorem q11EdgeS004G032082F03AtanRatio_exact : (q11EdgeS004G032082F03AtanReduced - (q11EdgeS004G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082F03AtanReduced * ((q11EdgeS004G032082F03AtanIndex : Rat) / 4)) = q11EdgeS004G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G032082F03AtanReduced = N3.frac (388173723612500000000) (2153749604729281422069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G032082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G032082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8614998418917125688276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 4 - (1 : Int) * 2153749604729281422069) * (8614998418917125688276 : Int) = (-601054710279281422069 : Int) * 2153749604729281422069 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082F03AtanReduced - ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-601054710279281422069) (8614998418917125688276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (1 : Int) * (2153749604729281422069 : Int) = (97043430903125000000 : Int) * 2153749604729281422069 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082F03AtanReduced * ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (97043430903125000000) (2153749604729281422069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2153749604729281422069 + (97043430903125000000 : Int) * 1) * (2153749604729281422069 : Int) = (2250793035632406422069 : Int) * 1 * 2153749604729281422069 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082F03AtanReduced * ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2250793035632406422069) (2153749604729281422069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8614998418917125688276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2153749604729281422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9003172142529625688276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2250793035632406422069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-601054710279281422069 : Int) * 2153749604729281422069 * (9003172142529625688276 : Int) = (-601054710279281422069 : Int) * 8614998418917125688276 * (2250793035632406422069 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F03AtanReduced - ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F03AtanReduced * ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-601054710279281422069) (9003172142529625688276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082F03AtanRatio = N3.frac (-601054710279281422069) (9003172142529625688276) := rfl
  have hInt35 : (9003172142529625688276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9003172142529625688276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-601054710279281422069 : Int) * 9003172142529625688276 = (-601054710279281422069 : Int) * 9003172142529625688276 := rfl
  have hBridge38 : ((q11EdgeS004G032082F03AtanReduced - ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F03AtanReduced * ((q11EdgeS004G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082F03AtanDown_exact : rdn q11EdgeS004G032082F03AtanRatio = q11EdgeS004G032082F03AtanDown := by
  have hBridge1 : q11EdgeS004G032082F03AtanRatio = N3.frac (-601054710279281422069) (9003172142529625688276) := rfl
  have hInt2 : 0 < (9003172142529625688276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73403755079 : Int) * 9003172142529625688276 ≤ (-601054710279281422069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2715527577076025965260 rfl
  have hInt4 : (-601054710279281422069 : Int) * 1099511627776 < ((-73403755079 : Int)+1) * 9003172142529625688276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6287644565453599723015 rfl
  have hBridge5 : (rdn q11EdgeS004G032082F03AtanRatio) = N3.frac (-73403755079) 1099511627776 := root129_rdn_cert (-73403755079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73403755079 : Int) * 1099511627776 = (-73403755079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082F03AtanRatio) = q11EdgeS004G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082F03AtanUp_exact : rup q11EdgeS004G032082F03AtanRatio = q11EdgeS004G032082F03AtanUp := by
  have hBridge1 : q11EdgeS004G032082F03AtanRatio = N3.frac (-601054710279281422069) (9003172142529625688276) := rfl
  have hInt2 : 0 < (9003172142529625688276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73403755078 : Int)-1) * 9003172142529625688276 < (-601054710279281422069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2715527577076025965259 rfl
  have hInt4 : (-601054710279281422069 : Int) * 1099511627776 ≤ (-73403755078 : Int) * 9003172142529625688276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6287644565453599723016 rfl
  have hBridge5 : (rup q11EdgeS004G032082F03AtanRatio) = N3.frac (-73403755078) 1099511627776 := root129_rup_cert (-73403755078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F03AtanUp = N3.frac (-36701877539) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73403755078 : Int) * 549755813888 = (-36701877539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082F03AtanRatio) = q11EdgeS004G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082F03AtanH0 : Rat := ((8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G032082F03AtanH1 : Rat := ((2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G032082F03AtanH2 : Rat := ((1220540486001304442692513884029780170290076251779577537300226158546328022293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G032082F03AtanH3 : Rat := ((144188926430363057720928541453970510973091787849695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G032082F03AtanH4 : Rat := ((13249691014423640557101767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F03AtanP1 : Rat := ((5388111259697818296241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082F03AtanP2 : Rat := ((29031742946882410318911609329406692034730081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082F03AtanP3 : Rat := ((156426261060749835388485574984900013825996746837141109723731925521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082F03AtanP4 : Rat := ((842842098533856578019858097063942731770276915480367046385696782084164191410282526266561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082F03AtanP5 : Rat := ((4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082F03AtanP6 : Rat := ((24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082F03AtanH6_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 6 0 = q11EdgeS004G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082F03AtanH5_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 5 1 = q11EdgeS004G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5388111259697818296241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH6)) = q11EdgeS004G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 5 0 q11EdgeS004G032082F03AtanH6 q11EdgeS004G032082F03AtanH5 q11EdgeS004G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6a00f737285044c : q11EdgeS004G032082F03AtanH4 = N3.frac (13249691014423640557101767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanH4_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 4 2 = q11EdgeS004G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH4 = N3.frac (13249691014423640557101767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6a00f737285044c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5388111259697818296241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5388111259697818296241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH5) = N3.frac (-5388111259697818296241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5388111259697818296241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249691014423640557101767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH5)) = N3.frac (13249691014423640557101767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249691014423640557101767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249691014423640557101767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH5)) = q11EdgeS004G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 4 1 q11EdgeS004G032082F03AtanH5 q11EdgeS004G032082F03AtanH4 q11EdgeS004G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16f0c6aa469d5d4c : q11EdgeS004G032082F03AtanH3 = N3.frac (144188926430363057720928541453970510973091787849695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanH3_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 3 3 = q11EdgeS004G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH3 = N3.frac (144188926430363057720928541453970510973091787849695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16f0c6aa469d5d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH4 = N3.frac (13249691014423640557101767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6a00f737285044c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5388111259697818296241 : Int) * (13249691014423640557101767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71390809342333025890893854991643996120790557847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH4) = N3.frac (-71390809342333025890893854991643996120790557847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71390809342333025890893854991643996120790557847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144188926430363057720928541453970510973091787849695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH4)) = N3.frac (144188926430363057720928541453970510973091787849695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144188926430363057720928541453970510973091787849695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144188926430363057720928541453970510973091787849695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH4)) = q11EdgeS004G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 3 2 q11EdgeS004G032082F03AtanH4 q11EdgeS004G032082F03AtanH3 q11EdgeS004G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_390afa80c6030eae : q11EdgeS004G032082F03AtanH2 = N3.frac (1220540486001304442692513884029780170290076251779577537300226158546328022293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanH2_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 2 4 = q11EdgeS004G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH2 = N3.frac (1220540486001304442692513884029780170290076251779577537300226158546328022293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_390afa80c6030eae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH3 = N3.frac (144188926430363057720928541453970510973091787849695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16f0c6aa469d5d4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5388111259697818296241 : Int) * (144188926430363057720928541453970510973091787849695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-776905978023179541742256797012472235674017751045280135609387789891496495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH3) = N3.frac (-776905978023179541742256797012472235674017751045280135609387789891496495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-776905978023179541742256797012472235674017751045280135609387789891496495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220540486001304442692513884029780170290076251779577537300226158546328022293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH3)) = N3.frac (1220540486001304442692513884029780170290076251779577537300226158546328022293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220540486001304442692513884029780170290076251779577537300226158546328022293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220540486001304442692513884029780170290076251779577537300226158546328022293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH3)) = q11EdgeS004G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 2 3 q11EdgeS004G032082F03AtanH3 q11EdgeS004G032082F03AtanH2 q11EdgeS004G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e913f86f15d124ee : q11EdgeS004G032082F03AtanH1 = N3.frac (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanH1_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 1 5 = q11EdgeS004G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH1 = N3.frac (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e913f86f15d124ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH2 = N3.frac (1220540486001304442692513884029780170290076251779577537300226158546328022293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_390afa80c6030eae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5388111259697818296241 : Int) * (1220540486001304442692513884029780170290076251779577537300226158546328022293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6576407935540675838792846710657912888033795805919648371757641169467387534884895258670216326100613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH2) = N3.frac (-6576407935540675838792846710657912888033795805919648371757641169467387534884895258670216326100613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6576407935540675838792846710657912888033795805919648371757641169467387534884895258670216326100613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH2)) = N3.frac (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH2)) = q11EdgeS004G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 1 4 q11EdgeS004G032082F03AtanH2 q11EdgeS004G032082F03AtanH1 q11EdgeS004G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57ba09035ce52ab2 : q11EdgeS004G032082F03AtanH0 = N3.frac (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanH0_exact : hsum (-q11EdgeS004G032082F03AtanDown ^ 2) 0 6 = q11EdgeS004G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge8 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (-5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F03AtanH0 = N3.frac (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57ba09035ce52ab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F03AtanH1 = N3.frac (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e913f86f15d124ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5388111259697818296241 : Int) * (2460488618553110469327457223915174779478089927516014300917075415865196395741754940017850994085644667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13257386429984344784973149716295383379372033386384664161984516358284316176665927338534418021883806371355058482162067796747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH1) = N3.frac (-13257386429984344784973149716295383379372033386384664161984516358284316176665927338534418021883806371355058482162067796747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13257386429984344784973149716295383379372033386384664161984516358284316176665927338534418021883806371355058482162067796747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH1)) = N3.frac (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F03AtanDown ^ 2)) * q11EdgeS004G032082F03AtanH1)) = q11EdgeS004G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F03AtanDown ^ 2) 0 5 q11EdgeS004G032082F03AtanH1 q11EdgeS004G032082F03AtanH0 q11EdgeS004G032082F03AtanH1_exact hBridge33
theorem q11EdgeS004G032082F03AtanP0_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91b0b2f8071710ce : q11EdgeS004G032082F03AtanP1 = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP1_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP1 = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91b0b2f8071710ce
  have hBridge2 : q11EdgeS004G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP0 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5388111259697818296241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5388111259697818296241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP0 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 0 q11EdgeS004G032082F03AtanP0 q11EdgeS004G032082F03AtanP1 q11EdgeS004G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38bf96d1e6521bdc : q11EdgeS004G032082F03AtanP2 = N3.frac (29031742946882410318911609329406692034730081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP2_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP2 = N3.frac (29031742946882410318911609329406692034730081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38bf96d1e6521bdc
  have hBridge2 : q11EdgeS004G032082F03AtanP1 = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91b0b2f8071710ce
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5388111259697818296241 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29031742946882410318911609329406692034730081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP1 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (29031742946882410318911609329406692034730081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29031742946882410318911609329406692034730081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29031742946882410318911609329406692034730081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP1 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 1 q11EdgeS004G032082F03AtanP1 q11EdgeS004G032082F03AtanP2 q11EdgeS004G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d71e7d917b71263 : q11EdgeS004G032082F03AtanP3 = N3.frac (156426261060749835388485574984900013825996746837141109723731925521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP3_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP3 = N3.frac (156426261060749835388485574984900013825996746837141109723731925521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d71e7d917b71263
  have hBridge2 : q11EdgeS004G032082F03AtanP2 = N3.frac (29031742946882410318911609329406692034730081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38bf96d1e6521bdc
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29031742946882410318911609329406692034730081 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (156426261060749835388485574984900013825996746837141109723731925521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP2 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (156426261060749835388485574984900013825996746837141109723731925521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156426261060749835388485574984900013825996746837141109723731925521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (156426261060749835388485574984900013825996746837141109723731925521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP2 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 2 q11EdgeS004G032082F03AtanP2 q11EdgeS004G032082F03AtanP3 q11EdgeS004G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24e8a16a3ad75f43 : q11EdgeS004G032082F03AtanP4 = N3.frac (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP4_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP4 = N3.frac (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24e8a16a3ad75f43
  have hBridge2 : q11EdgeS004G032082F03AtanP3 = N3.frac (156426261060749835388485574984900013825996746837141109723731925521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d71e7d917b71263
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156426261060749835388485574984900013825996746837141109723731925521 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP3 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP3 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 3 q11EdgeS004G032082F03AtanP3 q11EdgeS004G032082F03AtanP4 q11EdgeS004G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43d626b6feeefad3 : q11EdgeS004G032082F03AtanP5 = N3.frac (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP5_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP5 = N3.frac (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43d626b6feeefad3
  have hBridge2 : q11EdgeS004G032082F03AtanP4 = N3.frac (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24e8a16a3ad75f43
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (842842098533856578019858097063942731770276915480367046385696782084164191410282526266561 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP4 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP4 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 4 q11EdgeS004G032082F03AtanP4 q11EdgeS004G032082F03AtanP5 q11EdgeS004G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b7f38643442ac28 : q11EdgeS004G032082F03AtanP6 = N3.frac (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanP6_exact : (q11EdgeS004G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G032082F03AtanP6 = N3.frac (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b7f38643442ac28
  have hBridge2 : q11EdgeS004G032082F03AtanP5 = N3.frac (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43d626b6feeefad3
  have hBridge3 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73403755079 : Int) * (-73403755079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5388111259697818296241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F03AtanDown ^ 2) = (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanDown) := pow_two q11EdgeS004G032082F03AtanDown
  have hBridge10 : (q11EdgeS004G032082F03AtanDown ^ 2) = N3.frac (5388111259697818296241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4541327001257610657919094179701412542740394971365486975048630578501942910767982077264245318798083927630297201 : Int) * (5388111259697818296241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F03AtanP5 * (q11EdgeS004G032082F03AtanDown ^ 2)) = N3.frac (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F03AtanP5 * (q11EdgeS004G032082F03AtanDown ^ 2)) = q11EdgeS004G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F03AtanDown ^ 2) 5 q11EdgeS004G032082F03AtanP5 q11EdgeS004G032082F03AtanP6 q11EdgeS004G032082F03AtanP5_exact hBridge19
def q11EdgeS004G032082F03AtanSeries : QI := ⟨((-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071 : Rat) / (45045 * 2 ^ 520)), ((-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G032082F03AtanShifted : QI := ⟨((2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G032082F03AtanPositive : QI := ⟨((20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G032082F03AtanValue : QI := ⟨((1531046931217 : Rat) / 1099511627776), ((1531046931219 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e7cb441b0784f35 : q11EdgeS004G032082F03AtanSeries.lo = N3.frac (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a11b6b2c4a1e9ddd : q11EdgeS004G032082F03AtanSeries.hi = N3.frac (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanSeries_exact : atser q11EdgeS004G032082F03AtanRatio = q11EdgeS004G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082F03AtanRatio q11EdgeS004G032082F03AtanDown q11EdgeS004G032082F03AtanUp q11EdgeS004G032082F03AtanH0 q11EdgeS004G032082F03AtanP6 q11EdgeS004G032082F03AtanSeries
    q11EdgeS004G032082F03AtanDown_exact q11EdgeS004G032082F03AtanUp_exact q11EdgeS004G032082F03AtanH0_exact q11EdgeS004G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03AtanDown = N3.frac (-73403755079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082F03AtanUp = N3.frac (-36701877539) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082F03AtanH0 = N3.frac (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57ba09035ce52ab2
  have hBridge7 : q11EdgeS004G032082F03AtanP6 = N3.frac (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b7f38643442ac28
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73403755079 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73403755078 rfl
  have hBridge11 : q11EdgeS004G032082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-73403755079 : Int) * (8934238441141153918372786781274140761173058538766874807796250154055059694111688812053186731093793779554049432403407996751093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-655806650350912019491677199111335771989317821712973305069731146042873620467299064031016581930661472371319162378798726918427258297551347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) = N3.frac (-655806650350912019491677199111335771989317821712973305069731146042873620467299064031016581930661472371319162378798726918427258297551347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082F03AtanDown) = N3.frac (73403755079) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73403755079) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73403755079 : Int) * (24469175149445860216063104394374175554644600045997532986363046594795714219294636571318049666364160048802084354498585596334291121441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) = N3.frac (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat)) = N3.frac (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-655806650350912019491677199111335771989317821712973305069731146042873620467299064031016581930661472371319162378798726918427258297551347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) - (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat))) = N3.frac (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-655806650350912019491677199111335771989317821712973305069731146042873620467299064031016581930661472371319162378798726918427258297551347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1796129339655077145870366136573050607895681202666315045569216519220649562591981199019346433921752468645824887302311988965239465687339409548839 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10306680699694604837239831939674171613084569968976336902442216418519845456124035956958769648120655987697432410869846933200027776921507789759244838770422887520801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) + (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat))) = N3.frac (-10306680699694604837239831939674171613084569968976336902442216418519845456124035956958769648120655987697432410869846933200027776921507789759244838770422887520801) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36701877539 : Int) * 1099511627776 - (-73403755079 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G032082F03AtanUp - q11EdgeS004G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10306680699694604837239831939674171613084569968976336902442216418519845456124035956958769648120655987697432410869846933200027776921507789759244838770422887520801 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) + (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F03AtanUp - q11EdgeS004G032082F03AtanDown)) = N3.frac (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082F03AtanSeries.lo = N3.frac (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7cb441b0784f35
  have hBridge53 : q11EdgeS004G032082F03AtanSeries.hi = N3.frac (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a11b6b2c4a1e9ddd
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) - (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat))) = q11EdgeS004G032082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082F03AtanDown * q11EdgeS004G032082F03AtanH0) + (((-q11EdgeS004G032082F03AtanDown) * q11EdgeS004G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F03AtanUp - q11EdgeS004G032082F03AtanDown)) = q11EdgeS004G032082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f2dd2023a70e3832 : q11EdgeS004G032082F03AtanShifted.lo = N3.frac (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_580a81756637fcbf : q11EdgeS004G032082F03AtanShifted.hi = N3.frac (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanShifted_exact : atanS q11EdgeS004G032082F03AtanReduced = q11EdgeS004G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082F03AtanReduced q11EdgeS004G032082F03AtanRatio q11EdgeS004G032082F03AtanIndex q11EdgeS004G032082F03AtanSeries q11EdgeS004G032082F03AtanShifted
    q11EdgeS004G032082F03AtanIndex_exact q11EdgeS004G032082F03AtanRatio_exact q11EdgeS004G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082F03AtanSeries.lo = N3.frac (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7cb441b0784f35
  have hBridge9 : q11EdgeS004G032082F03AtanSeries.hi = N3.frac (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a11b6b2c4a1e9ddd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10306680699694617284416155749358792494721896420217049619512950896083111250794514156060238410550365191768219488614454648766496781943591318868742052032531060975071 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G032082F03AtanSeries.lo) = N3.frac (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10306680699553985673790848069611587565868536792733891299105872793029394730877711086983633305762336799284937415028952529087664015593182335694771297958801046542881 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G032082F03AtanSeries.hi) = N3.frac (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082F03AtanShifted.lo = N3.frac (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2dd2023a70e3832
  have hBridge21 : q11EdgeS004G032082F03AtanShifted.hi = N3.frac (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_580a81756637fcbf
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G032082F03AtanSeries.lo) = q11EdgeS004G032082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G032082F03AtanSeries.hi) = q11EdgeS004G032082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a765381d59b7498 : q11EdgeS004G032082F03AtanPositive.lo = N3.frac (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00b4ae0c2ea4cdcb : q11EdgeS004G032082F03AtanPositive.hi = N3.frac (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F03AtanPositive_exact : atanP q11EdgeS004G032082F03AtanMagnitude = q11EdgeS004G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082F03AtanMagnitude q11EdgeS004G032082F03AtanReduced q11EdgeS004G032082F03AtanShifted q11EdgeS004G032082F03AtanPositive
    q11EdgeS004G032082F03AtanReduced_exact q11EdgeS004G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03AtanMagnitude = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (2153749604729281422069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1765575881116781422068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082F03AtanShifted.lo = N3.frac (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2dd2023a70e3832
  have hBridge24 : q11EdgeS004G032082F03AtanShifted.hi = N3.frac (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_580a81756637fcbf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2629285779356036192535206041515780130025950134373304282504017284653105450531033881001817804929133903051438470168392325237326786674116217794002738484014909471257795220233316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F03AtanShifted.hi) = N3.frac (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2629285779342624516992896042970344392085665467455715125601801344544932870567065921064186398385003977385474079165823380296017327112097037646426128488823597572766184015668909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F03AtanShifted.lo) = N3.frac (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082F03AtanPositive.lo = N3.frac (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a765381d59b7498
  have hBridge46 : q11EdgeS004G032082F03AtanPositive.hi = N3.frac (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00b4ae0c2ea4cdcb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F03AtanShifted.hi) = q11EdgeS004G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F03AtanShifted.lo) = q11EdgeS004G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082F03AtanValue_exact : atanI q11EdgeS004G032082F03AtanArgument = q11EdgeS004G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082F03AtanArgument q11EdgeS004G032082F03AtanMagnitude q11EdgeS004G032082F03AtanPositive q11EdgeS004G032082F03AtanValue
    q11EdgeS004G032082F03AtanMagnitude_exact q11EdgeS004G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03AtanArgument = N3.frac (2153749604729281422069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (2153749604729281422069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2153749604729281422069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F03AtanPositive.lo = N3.frac (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a765381d59b7498
  have hBridge10 : q11EdgeS004G032082F03AtanPositive.hi = N3.frac (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00b4ae0c2ea4cdcb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1531046931217 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1373888938645671818711231779707066761415713648651660214276871562927099234653339052761820314335091961618751839833670163915889444150121599068327519035042627272957197164899991552 rfl
  have hInt13 : (20532087199104460737437762586349618326903482679558622275383765042019511703653667771606788142770753448435238355829460769172902428785615877613101033494600034672227124511912695377 : Int) * 1099511627776 < ((1531046931217 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13371099054622499234763181209652853619744150447749325129950614404661935451251517479709869816546943314267417228818924175945129687960819153940390833491301564727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G032082F03AtanPositive.lo) = N3.frac (1531046931217) 1099511627776 := root129_rdn_cert (1531046931217 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1531046931219 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1375194233167763575208371733753584819114301036527791517404278407459413515003635296065711977479920160039597485394435459832206589764089741324216336348682176413317128443444330495 rfl
  have hInt17 : (20532087199117872413053797524861394920111139411423011034191780302609689210338773161382364722744407656763561197486439890493642733690898029459982739150346050335762327479108823471 : Int) * 1099511627776 ≤ (1531046931219 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13369793760100407478266041255606335562045563059873193826823207560129621170901221236405978153402115115846571583258158880028812542346851011684502016177662015586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G032082F03AtanPositive.hi) = N3.frac (1531046931219) 1099511627776 := root129_rup_cert (1531046931219 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082F03AtanValue.lo = N3.frac (1531046931217) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082F03AtanValue.hi = N3.frac (1531046931219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1531046931217 : Int) * 1099511627776 = (1531046931217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082F03AtanPositive.lo) = q11EdgeS004G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1531046931219 : Int) * 1099511627776 = (1531046931219 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082F03AtanPositive.hi) = q11EdgeS004G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082F03 : EV := ⟨⟨((5500290064335 : Rat) / 1099511627776), ((5500290064343 : Rat) / 1099511627776)⟩, ⟨((3712900548737 : Rat) / 2199023255552), ((3712900548739 : Rat) / 2199023255552)⟩, ⟨((1531046931217 : Rat) / 1099511627776), ((1531046931219 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082F03AtU_exact : edge q11EdgeS004G032082F03U q11EdgeS004G032082Y = q11EdgeS004G032082F03 := by
  refine q11Edge082_exact q11EdgeS004G032082F03U q11EdgeS004G032082Y q11EdgeS004G032082F03LogArgument q11EdgeS004G032082F03AtanArgument q11EdgeS004G032082F03LogValue q11EdgeS004G032082F03AtanValue q11EdgeS004G032082F03
    q11EdgeS004G032082F03LogArgument_exact q11EdgeS004G032082F03AtanArgument_exact q11EdgeS004G032082F03LogValue_exact q11EdgeS004G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F03U = N3.frac (2153749604729281422069) (404445669809923405000) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (404445669809923405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404445669809923404999 rfl
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (2153749604729281422069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2153749604729281422069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082F03LogValue.lo = N3.frac (3712900548737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082F03LogValue.hi = N3.frac (3712900548739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3712900548737 : Int) * (2199023255552 : Int) = (3712900548737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) = N3.frac (3712900548737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3712900548739 : Int) * (2199023255552 : Int) = (3712900548739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) = N3.frac (3712900548739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082F03AtanValue.lo = N3.frac (1531046931217) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082F03AtanValue.hi = N3.frac (1531046931219) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3712900548737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1513877293185 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (1513877293185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2153749604729281422069 : Int) * (1513877293185 : Int) * (177877086703865401419772198912000 : Int) = (652102524361165646790385048459953 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (652102524361165646790385048459953) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1531046931217 : Int) * (2779329479747896897183940608 : Int) = (3714451176974962851633828125 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.lo) = N3.frac (3714451176974962851633828125) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((652102524361165646790385048459953 : Int) * 2779329479747896897183940608 + (3714451176974962851633828125 : Int) * 177877086703865401419772198912000) * (177877086703865401419772198912000 : Int) = (889827399687563269294950048459953 : Int) * 177877086703865401419772198912000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.lo)) = N3.frac (889827399687563269294950048459953) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3712900548739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1513877293187 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (1513877293187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2153749604729281422069 : Int) * (1513877293187 : Int) * (889385433519327007098860994560000 : Int) = (3260512621810135733161383805143903 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (3260512621810135733161383805143903) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1531046931219 : Int) * (2779329479747896897183940608 : Int) = (3714451176979815023178984375 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.hi) = N3.frac (3714451176979815023178984375) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3260512621810135733161383805143903 : Int) * 2779329479747896897183940608 + (3714451176979815023178984375 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (4449136998443676540578658805143903 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.hi)) = N3.frac (4449136998443676540578658805143903) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (177877086703865401419772198912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5500290064335 : Int) * 177877086703865401419772198912000 ≤ (889827399687563269294950048459953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31842177139339344084107974934528 rfl
  have hInt80 : (889827399687563269294950048459953 : Int) * 1099511627776 < ((5500290064335 : Int)+1) * 177877086703865401419772198912000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146034909564526057335664223977471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.lo))) = N3.frac (5500290064335) 1099511627776 := root129_rdn_cert (5500290064335 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5500290064343 : Int)-1) * 889385433519327007098860994560000 < (4449136998443676540578658805143903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376864409333229287351477472329727 rfl
  have hInt84 : (4449136998443676540578658805143903 : Int) * 1099511627776 ≤ (5500290064343 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512521024186097719747383522230272 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.hi))) = N3.frac (5500290064343) 1099511627776 := root129_rup_cert (5500290064343 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082F03.g.lo = N3.frac (5500290064335) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5500290064335 : Int) * 1099511627776 = (5500290064335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.lo))) = q11EdgeS004G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082F03.g.hi = N3.frac (5500290064343) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5500290064343 : Int) * 1099511627776 = (5500290064343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F03AtanValue.hi))) = q11EdgeS004G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082F03.l.lo = N3.frac (3712900548737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3712900548737 : Int) * 2199023255552 = (3712900548737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.lo) = q11EdgeS004G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082F03.l.hi = N3.frac (3712900548739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3712900548739 : Int) * 2199023255552 = (3712900548739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F03LogValue.hi) = q11EdgeS004G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082F03.a.lo = N3.frac (1531046931217) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1531046931217 : Int) * 1099511627776 = (1531046931217 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082F03AtanValue.lo = q11EdgeS004G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082F03.a.hi = N3.frac (1531046931219) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1531046931219 : Int) * 1099511627776 = (1531046931219 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082F03AtanValue.hi = q11EdgeS004G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082F03_exact : edge (q11EdgeS004G032082X + frequencyEdge 3) q11EdgeS004G032082Y = q11EdgeS004G032082F03 := by
  rw [q11EdgeS004G032082F03U_exact]
  exact q11EdgeS004G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
