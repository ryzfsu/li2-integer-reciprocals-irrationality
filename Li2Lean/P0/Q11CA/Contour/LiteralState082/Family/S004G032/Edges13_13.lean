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
def q11EdgeS004G032082F04U : Rat := ((2558195274539204827069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082F04LogArgument : Rat := ((6695041902377911096992704239346510195130761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082F04AtanArgument : Rat := ((28743767129653986821 : Rat) / 4361502512500000000)
theorem q11EdgeS004G032082F04U_exact : q11EdgeS004G032082X + frequencyEdge 4 = q11EdgeS004G032082F04U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 2 + (9 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (2558195274539204827069 : Int) * 404445669809923405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G032082X + frequencyEdge 4) = N3.frac (2558195274539204827069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082F04U = N3.frac (2558195274539204827069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2558195274539204827069 : Int) * 404445669809923405000 = (2558195274539204827069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X + frequencyEdge 4) = q11EdgeS004G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082F04LogArgument_exact : q11EdgeS004G032082F04U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082F04LogArgument := by
  have hBridge1 : q11EdgeS004G032082F04U = N3.frac (2558195274539204827069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558195274539204827069 : Int) * (2558195274539204827069 : Int) * (163576299827997588403941811966794025000000 : Int) = (6544363062674717556942547989346510195130761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082F04U * q11EdgeS004G032082F04U) = N3.frac (6544363062674717556942547989346510195130761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04U ^ 2) = (q11EdgeS004G032082F04U * q11EdgeS004G032082F04U) := pow_two q11EdgeS004G032082F04U
  have hBridge8 : (q11EdgeS004G032082F04U ^ 2) = N3.frac (6544363062674717556942547989346510195130761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6544363062674717556942547989346510195130761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082F04U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082F04LogArgument = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 = (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082F04U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082F04AtanArgument_exact : q11EdgeS004G032082F04U / q11EdgeS004G032082Y = q11EdgeS004G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G032082F04U = N3.frac (2558195274539204827069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2558195274539204827069 : Int) * 80889133961984681 * (4361502512500000000 : Int) = (28743767129653986821 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082F04U / q11EdgeS004G032082Y) = N3.frac (28743767129653986821) (4361502512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082F04AtanArgument = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hInt10 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28743767129653986821 : Int) * 4361502512500000000 = (28743767129653986821 : Int) * 4361502512500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082F04U / q11EdgeS004G032082Y) = q11EdgeS004G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082F04LogK : Int := 5
def q11EdgeS004G032082F04LogDown : Rat := ((1406315513741 : Rat) / 1099511627776)
def q11EdgeS004G032082F04LogUp : Rat := ((703157756871 : Rat) / 549755813888)
def q11EdgeS004G032082F04LogY : Rat := ((306803885965 : Rat) / 2505827141517)
theorem q11EdgeS004G032082F04LogK_exact : logRed q11EdgeS004G032082F04LogArgument = q11EdgeS004G032082F04LogK := by
  have hBridge1 : q11EdgeS004G032082F04LogArgument = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-76107439585999014507322905234804929769159 : Int) * 6695041902377911096992704239346510195130761 + (3115014202220913026999949897878883682135582 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082F04LogArgument.num = (6695041902377911096992704239346510195130761 : Int) ∧ q11EdgeS004G032082F04LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-76107439585999014507322905234804929769159) (3115014202220913026999949897878883682135582) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6695041902377911096992704239346510195130761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6695041902377911096992704239346510195130761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6695041902377911096992704239346510195130761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10468883188991845657852275965874817600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6695041902377911096992704239346510195130761 : Int) * 1 * (10468883188991845657852275965874817600000000 : Int) = (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082F04LogArgument / pow2z (6 : Int)) = N3.frac (6695041902377911096992704239346510195130761) (10468883188991845657852275965874817600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10468883188991845657852275965874817600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10468883188991845657852275965874817599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6695041902377911096992704239346510195130761 : Int) * 3 ≤ (4 : Int) * 10468883188991845657852275965874817600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21790407048833649340430991145459739814607717 rfl
  have hBridge42 : (q11EdgeS004G032082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10468883188991845657852275965874817600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10468883188991845657852275965874817599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (6695041902377911096992704239346510195130761 : Int) * 3 < (2 : Int) * 10468883188991845657852275965874817600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852640670849958024726439213710104614607716 rfl
  have hBridge46 : (q11EdgeS004G032082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 136 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6695041902377911096992704239346510195130761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G032082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G032082F04LogDown_exact : rdn (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK) = q11EdgeS004G032082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogArgument = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6695041902377911096992704239346510195130761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK) = N3.frac (6695041902377911096992704239346510195130761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5234441594495922828926137982937408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1406315513741 : Int) * 5234441594495922828926137982937408800000000 ≤ (6695041902377911096992704239346510195130761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1271804269910263782341782333868095479617536 rfl
  have hInt18 : (6695041902377911096992704239346510195130761 : Int) * 1099511627776 < ((1406315513741 : Int)+1) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962637324585659046584355649069313320382463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK)) = N3.frac (1406315513741) 1099511627776 := root129_rdn_cert (1406315513741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F04LogDown = N3.frac (1406315513741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406315513741 : Int) * 1099511627776 = (1406315513741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK)) = q11EdgeS004G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F04LogUp_exact : rup (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK) = q11EdgeS004G032082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogArgument = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6695041902377911096992704239346510195130761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (6695041902377911096992704239346510195130761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK) = N3.frac (6695041902377911096992704239346510195130761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5234441594495922828926137982937408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1406315513742 : Int)-1) * 5234441594495922828926137982937408800000000 < (6695041902377911096992704239346510195130761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271804269910263782341782333868095479617535 rfl
  have hInt18 : (6695041902377911096992704239346510195130761 : Int) * 1099511627776 ≤ (1406315513742 : Int) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3962637324585659046584355649069313320382464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK)) = N3.frac (1406315513742) 1099511627776 := root129_rup_cert (1406315513742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F04LogUp = N3.frac (703157756871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406315513742 : Int) * 549755813888 = (703157756871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082F04LogArgument / pow2z q11EdgeS004G032082F04LogK)) = q11EdgeS004G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F04LogY_exact : logCoordinate q11EdgeS004G032082F04LogDown = q11EdgeS004G032082F04LogY := by
  have hBridge1 : q11EdgeS004G032082F04LogDown = N3.frac (1406315513741) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1406315513741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (306803885965 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082F04LogDown - (1 : Rat)) = N3.frac (306803885965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1406315513741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2505827141517 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082F04LogDown + (1 : Rat)) = N3.frac (2505827141517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (306803885965 : Int) * 1099511627776 * (2505827141517 : Int) = (306803885965 : Int) * 1099511627776 * (2505827141517 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082F04LogDown - (1 : Rat)) / (q11EdgeS004G032082F04LogDown + (1 : Rat))) = N3.frac (306803885965) (2505827141517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082F04LogDown = ((q11EdgeS004G032082F04LogDown - (1 : Rat)) / (q11EdgeS004G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082F04LogDown = N3.frac (306803885965) (2505827141517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt23 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306803885965 : Int) * 2505827141517 = (306803885965 : Int) * 2505827141517 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082F04LogDown = q11EdgeS004G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082F04LogH0 : Rat := ((35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588 : Rat) / 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313)
def q11EdgeS004G032082F04LogH1 : Rat := ((1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899 : Rat) / 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617)
def q11EdgeS004G032082F04LogH2 : Rat := ((917609512844677567116030208655065997983110881259085462824676079782347996128 : Rat) / 4538873597865450424391746756050601444306324449966913474798897484352592143765)
def q11EdgeS004G032082F04LogH3 : Rat := ((20896498445102646906125531173801091113053139515211 : Rat) / 144569229415562590139522918883790309016425076585577)
def q11EdgeS004G032082F04LogH4 : Rat := ((2589556441288328633759452 : Rat) / 23023622098265283531891393)
def q11EdgeS004G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F04LogP1 : Rat := ((94128624443224723981225 : Rat) / 6279169663163259145061289)
def q11EdgeS004G032082F04LogP2 : Rat := ((8860197939573642978713178117033087614152500625 : Rat) / 39427971658789797310778977877397357004479566341521)
def q11EdgeS004G032082F04LogP3 : Rat := ((833998244346760946440079117422426598751107847493654363469739300765625 : Rat) / 247574923519933659512277095784578260598526788180013462261758044601050480569)
def q11EdgeS004G032082F04LogP4 : Rat := ((78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625 : Rat) / 1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441)
def q11EdgeS004G032082F04LogP5 : Rat := ((7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625 : Rat) / 9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449)
def q11EdgeS004G032082F04LogP6 : Rat := ((695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625 : Rat) / 61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761)
theorem q11EdgeS004G032082F04LogH6_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 6 0 = q11EdgeS004G032082F04LogH6 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082F04LogH5_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 5 1 = q11EdgeS004G032082F04LogH5 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6279169663163259145061289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH6)) = q11EdgeS004G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 5 0 q11EdgeS004G032082F04LogH6 q11EdgeS004G032082F04LogH5 q11EdgeS004G032082F04LogH6_exact hBridge32
theorem q11EdgeS004G032082F04LogH4_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 4 2 = q11EdgeS004G032082F04LogH4 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH4 = N3.frac (2589556441288328633759452) (23023622098265283531891393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69070866294795850595674179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (1 : Int) * (69070866294795850595674179 : Int) = (94128624443224723981225 : Int) * 6279169663163259145061289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH5) = N3.frac (94128624443224723981225) (69070866294795850595674179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69070866294795850595674179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23023622098265283531891393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69070866294795850595674179 + (94128624443224723981225 : Int) * 9) * (23023622098265283531891393 : Int) = (2589556441288328633759452 : Int) * 9 * 69070866294795850595674179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH5)) = N3.frac (2589556441288328633759452) (23023622098265283531891393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23023622098265283531891393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23023622098265283531891393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2589556441288328633759452 : Int) * 23023622098265283531891393 = (2589556441288328633759452 : Int) * 23023622098265283531891393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH5)) = q11EdgeS004G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 4 1 q11EdgeS004G032082F04LogH5 q11EdgeS004G032082F04LogH4 q11EdgeS004G032082F04LogH5_exact hBridge32
theorem q11EdgeS004G032082F04LogH3_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 3 3 = q11EdgeS004G032082F04LogH3 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH3 = N3.frac (20896498445102646906125531173801091113053139515211) (144569229415562590139522918883790309016425076585577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH4 = N3.frac (2589556441288328633759452) (23023622098265283531891393) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23023622098265283531891393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (2589556441288328633759452 : Int) * (144569229415562590139522918883790309016425076585577 : Int) = (243751385736562600479399904688189824992414288700 : Int) * 6279169663163259145061289 * 23023622098265283531891393 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH4) = N3.frac (243751385736562600479399904688189824992414288700) (144569229415562590139522918883790309016425076585577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144569229415562590139522918883790309016425076585577 + (243751385736562600479399904688189824992414288700 : Int) * 7) * (144569229415562590139522918883790309016425076585577 : Int) = (20896498445102646906125531173801091113053139515211 : Int) * 7 * 144569229415562590139522918883790309016425076585577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH4)) = N3.frac (20896498445102646906125531173801091113053139515211) (144569229415562590139522918883790309016425076585577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20896498445102646906125531173801091113053139515211 : Int) * 144569229415562590139522918883790309016425076585577 = (20896498445102646906125531173801091113053139515211 : Int) * 144569229415562590139522918883790309016425076585577 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH4)) = q11EdgeS004G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 3 2 q11EdgeS004G032082F04LogH4 q11EdgeS004G032082F04LogH3 q11EdgeS004G032082F04LogH4_exact hBridge32
theorem q11EdgeS004G032082F04LogH2_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 2 4 = q11EdgeS004G032082F04LogH2 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH2 = N3.frac (917609512844677567116030208655065997983110881259085462824676079782347996128) (4538873597865450424391746756050601444306324449966913474798897484352592143765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH3 = N3.frac (20896498445102646906125531173801091113053139515211) (144569229415562590139522918883790309016425076585577) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144569229415562590139522918883790309016425076585577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (907774719573090084878349351210120288861264889993382694959779496870518428753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (20896498445102646906125531173801091113053139515211 : Int) * (907774719573090084878349351210120288861264889993382694959779496870518428753 : Int) = (1966958654317496447536171488989141824369198253140553572979316582365913475 : Int) * 6279169663163259145061289 * 144569229415562590139522918883790309016425076585577 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH3) = N3.frac (1966958654317496447536171488989141824369198253140553572979316582365913475) (907774719573090084878349351210120288861264889993382694959779496870518428753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (907774719573090084878349351210120288861264889993382694959779496870518428753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4538873597865450424391746756050601444306324449966913474798897484352592143765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 907774719573090084878349351210120288861264889993382694959779496870518428753 + (1966958654317496447536171488989141824369198253140553572979316582365913475 : Int) * 5) * (4538873597865450424391746756050601444306324449966913474798897484352592143765 : Int) = (917609512844677567116030208655065997983110881259085462824676079782347996128 : Int) * 5 * 907774719573090084878349351210120288861264889993382694959779496870518428753 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH3)) = N3.frac (917609512844677567116030208655065997983110881259085462824676079782347996128) (4538873597865450424391746756050601444306324449966913474798897484352592143765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4538873597865450424391746756050601444306324449966913474798897484352592143765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4538873597865450424391746756050601444306324449966913474798897484352592143765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (917609512844677567116030208655065997983110881259085462824676079782347996128 : Int) * 4538873597865450424391746756050601444306324449966913474798897484352592143765 = (917609512844677567116030208655065997983110881259085462824676079782347996128 : Int) * 4538873597865450424391746756050601444306324449966913474798897484352592143765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH3)) = q11EdgeS004G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 2 3 q11EdgeS004G032082F04LogH3 q11EdgeS004G032082F04LogH2 q11EdgeS004G032082F04LogH3_exact hBridge32
theorem q11EdgeS004G032082F04LogH1_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 1 5 = q11EdgeS004G032082F04LogH1 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH1 = N3.frac (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899) (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH2 = N3.frac (917609512844677567116030208655065997983110881259085462824676079782347996128) (4538873597865450424391746756050601444306324449966913474798897484352592143765) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4538873597865450424391746756050601444306324449966913474798897484352592143765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (917609512844677567116030208655065997983110881259085462824676079782347996128 : Int) * (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) = (17274664244017409633885624566693879380707514696539023001882386518573324530217169025974457008939360 : Int) * 6279169663163259145061289 * 4538873597865450424391746756050601444306324449966913474798897484352592143765 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH2) = N3.frac (17274664244017409633885624566693879380707514696539023001882386518573324530217169025974457008939360) (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 + (17274664244017409633885624566693879380707514696539023001882386518573324530217169025974457008939360 : Int) * 3) * (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) = (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899 : Int) * 3 * 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH2)) = N3.frac (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899) (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899 : Int) * 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 = (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899 : Int) * 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH2)) = q11EdgeS004G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 1 4 q11EdgeS004G032082F04LogH2 q11EdgeS004G032082F04LogH1 q11EdgeS004G032082F04LogH2_exact hBridge32
theorem q11EdgeS004G032082F04LogH0_exact : hsum (q11EdgeS004G032082F04LogY ^ 2) 0 6 = q11EdgeS004G032082F04LogH0 := by
  have hBridge1 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt2 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge6 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge8 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F04LogH0 = N3.frac (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588) (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F04LogH1 = N3.frac (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899) (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617) := rfl
  have hInt19 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94128624443224723981225 : Int) * (1917298490953978108553879074129177718947517321412019383296378119918072190845972322428526257063886899 : Int) * (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) = (180472669600568501126995431808347649708169788891366745205838600346271866535933720850601118662183383554795716700116399471275 : Int) * 6279169663163259145061289 * 5700071480129882096759980348687451518700429420146441080883487200198496598947265460207655400164842617 := rfl
  have hBridge23 : ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH1) = N3.frac (180472669600568501126995431808347649708169788891366745205838600346271866535933720850601118662183383554795716700116399471275) (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 + (180472669600568501126995431808347649708169788891366745205838600346271866535933720850601118662183383554795716700116399471275 : Int) * 1) * (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) = (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588 : Int) * 1 * 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH1)) = N3.frac (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588) (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588 : Int) * 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 = (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588 : Int) * 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F04LogY ^ 2) * q11EdgeS004G032082F04LogH1)) = q11EdgeS004G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 0 5 q11EdgeS004G032082F04LogH1 q11EdgeS004G032082F04LogH0 q11EdgeS004G032082F04LogH1_exact hBridge32
theorem q11EdgeS004G032082F04LogP0_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F04LogP0 := by
  have hBridge1 : q11EdgeS004G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082F04LogP1_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F04LogP1 := by
  have hBridge1 : q11EdgeS004G032082F04LogP1 = N3.frac (94128624443224723981225) (6279169663163259145061289) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94128624443224723981225 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 1 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP0 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94128624443224723981225 : Int) * 6279169663163259145061289 = (94128624443224723981225 : Int) * 6279169663163259145061289 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP0 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 0 q11EdgeS004G032082F04LogP0 q11EdgeS004G032082F04LogP1 q11EdgeS004G032082F04LogP0_exact hBridge19
theorem q11EdgeS004G032082F04LogP2_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F04LogP2 := by
  have hBridge1 : q11EdgeS004G032082F04LogP2 = N3.frac (8860197939573642978713178117033087614152500625) (39427971658789797310778977877397357004479566341521) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP1 = N3.frac (94128624443224723981225) (6279169663163259145061289) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39427971658789797310778977877397357004479566341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94128624443224723981225 : Int) * (94128624443224723981225 : Int) * (39427971658789797310778977877397357004479566341521 : Int) = (8860197939573642978713178117033087614152500625 : Int) * 6279169663163259145061289 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP1 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (8860197939573642978713178117033087614152500625) (39427971658789797310778977877397357004479566341521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39427971658789797310778977877397357004479566341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39427971658789797310778977877397357004479566341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8860197939573642978713178117033087614152500625 : Int) * 39427971658789797310778977877397357004479566341521 = (8860197939573642978713178117033087614152500625 : Int) * 39427971658789797310778977877397357004479566341521 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP1 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 1 q11EdgeS004G032082F04LogP1 q11EdgeS004G032082F04LogP2 q11EdgeS004G032082F04LogP1_exact hBridge19
theorem q11EdgeS004G032082F04LogP3_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F04LogP3 := by
  have hBridge1 : q11EdgeS004G032082F04LogP3 = N3.frac (833998244346760946440079117422426598751107847493654363469739300765625) (247574923519933659512277095784578260598526788180013462261758044601050480569) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP2 = N3.frac (8860197939573642978713178117033087614152500625) (39427971658789797310778977877397357004479566341521) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (39427971658789797310778977877397357004479566341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247574923519933659512277095784578260598526788180013462261758044601050480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8860197939573642978713178117033087614152500625 : Int) * (94128624443224723981225 : Int) * (247574923519933659512277095784578260598526788180013462261758044601050480569 : Int) = (833998244346760946440079117422426598751107847493654363469739300765625 : Int) * 39427971658789797310778977877397357004479566341521 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP2 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (833998244346760946440079117422426598751107847493654363469739300765625) (247574923519933659512277095784578260598526788180013462261758044601050480569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247574923519933659512277095784578260598526788180013462261758044601050480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247574923519933659512277095784578260598526788180013462261758044601050480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833998244346760946440079117422426598751107847493654363469739300765625 : Int) * 247574923519933659512277095784578260598526788180013462261758044601050480569 = (833998244346760946440079117422426598751107847493654363469739300765625 : Int) * 247574923519933659512277095784578260598526788180013462261758044601050480569 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP2 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 2 q11EdgeS004G032082F04LogP2 q11EdgeS004G032082F04LogP3 q11EdgeS004G032082F04LogP2_exact hBridge19
theorem q11EdgeS004G032082F04LogP4_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F04LogP4 := by
  have hBridge1 : q11EdgeS004G032082F04LogP4 = N3.frac (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625) (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP3 = N3.frac (833998244346760946440079117422426598751107847493654363469739300765625) (247574923519933659512277095784578260598526788180013462261758044601050480569) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (247574923519933659512277095784578260598526788180013462261758044601050480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (833998244346760946440079117422426598751107847493654363469739300765625 : Int) * (94128624443224723981225 : Int) * (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 : Int) = (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625 : Int) * 247574923519933659512277095784578260598526788180013462261758044601050480569 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP3 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625) (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625 : Int) * 1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 = (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625 : Int) * 1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP3 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 3 q11EdgeS004G032082F04LogP3 q11EdgeS004G032082F04LogP4 q11EdgeS004G032082F04LogP3_exact hBridge19
theorem q11EdgeS004G032082F04LogP5_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F04LogP5 := by
  have hBridge1 : q11EdgeS004G032082F04LogP5 = N3.frac (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625) (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP4 = N3.frac (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625) (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78503107528425028396761709516379855069748035372291994973059423183367951009652773940625390625 : Int) * (94128624443224723981225 : Int) * (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 : Int) = (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625 : Int) * 1554564949126331480934540095096577686918298932767211203877314690963226345167436034602087836408593441 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP4 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625) (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625 : Int) * 9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 = (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625 : Int) * 9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP4 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 4 q11EdgeS004G032082F04LogP4 q11EdgeS004G032082F04LogP5 q11EdgeS004G032082F04LogP4_exact hBridge19
theorem q11EdgeS004G032082F04LogP6_exact : (q11EdgeS004G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F04LogP6 := by
  have hBridge1 : q11EdgeS004G032082F04LogP6 = N3.frac (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625) (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761) := rfl
  have hBridge2 : q11EdgeS004G032082F04LogP5 = N3.frac (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625) (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449) := rfl
  have hBridge3 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hInt4 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge8 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge10 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge9.trans hBridge8
  have hInt11 : (9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7389389526169206976102715294665232505051240242576215161520837929712992984666297135245264504455600316422570791015625 : Int) * (94128624443224723981225 : Int) * (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 : Int) = (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625 : Int) * 9761377067970995934102638159718526213848777611677882550971665389870311803994763303614403887158441069739674580235914228405449 * 6279169663163259145061289 := rfl
  have hBridge15 : (q11EdgeS004G032082F04LogP5 * (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625) (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625 : Int) * 61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 = (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625 : Int) * 61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 := rfl
  have hBridge19 : (q11EdgeS004G032082F04LogP5 * (q11EdgeS004G032082F04LogY ^ 2)) = q11EdgeS004G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04LogY ^ 2) 5 q11EdgeS004G032082F04LogP5 q11EdgeS004G032082F04LogP6 q11EdgeS004G032082F04LogP5_exact hBridge19
def q11EdgeS004G032082F04LogPositive : QI := ⟨((4081214505731 : Rat) / 1099511627776), ((4081214505739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F04LogPositive_exact : logPos q11EdgeS004G032082F04LogArgument q11EdgeS004G032082F04LogK = q11EdgeS004G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082F04LogArgument q11EdgeS004G032082F04LogK q11EdgeS004G032082F04LogDown q11EdgeS004G032082F04LogUp q11EdgeS004G032082F04LogY q11EdgeS004G032082F04LogH0 q11EdgeS004G032082F04LogP6 q11EdgeS004G032082F04LogPositive
    q11EdgeS004G032082F04LogDown_exact q11EdgeS004G032082F04LogUp_exact q11EdgeS004G032082F04LogY_exact q11EdgeS004G032082F04LogH0_exact q11EdgeS004G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04LogDown = N3.frac (1406315513741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082F04LogUp = N3.frac (703157756871) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082F04LogY = N3.frac (306803885965) (2505827141517) := rfl
  have hBridge7 : q11EdgeS004G032082F04LogH0 = N3.frac (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588) (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313) := rfl
  have hBridge8 : q11EdgeS004G032082F04LogP6 = N3.frac (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625) (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1406315513741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406315513740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2505827141517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505827141516 rfl
  have hInt15 : (0 : Int) * 2505827141517 ≤ (306803885965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306803885965 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306803885965 : Int) * (35972188585494220259503335350776277100487021031710269432101945029870748481183399167436748704909800639266935844231801903624588 : Int) * (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) = (11036407244695443405663254006496718193765060846575394151766030453199163635710188546417340191011507910940537085948664754266108016922107420 : Int) * 2505827141517 * 35791715915893651758376339918967929450778851242818902686896106429524476614647465446586147586247617255712140127531685504153313 := rfl
  have hBridge21 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0) = N3.frac (11036407244695443405663254006496718193765060846575394151766030453199163635710188546417340191011507910940537085948664754266108016922107420) (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11036407244695443405663254006496718193765060846575394151766030453199163635710188546417340191011507910940537085948664754266108016922107420 : Int) * (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) = (22072814489390886811326508012993436387530121693150788303532060906398327271420377092834680382023015821881074171897329508532216033844214840 : Int) * 1 * 89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) = N3.frac (22072814489390886811326508012993436387530121693150788303532060906398327271420377092834680382023015821881074171897329508532216033844214840) (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (153590521872041123688096356449083570715893957682074336942443354038149657787067573361842426660248039749459743459229219564172856768208190595459016567778663510765437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306803885965 : Int) * (695553071573479576957851224278766597492794163316950170373093200026213116556510631228072986904410830458921570530445054027528303711181640625 : Int) * (153590521872041123688096356449083570715893957682074336942443354038149657787067573361842426660248039749459743459229219564172856768208190595459016567778663510765437 : Int) = (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 2505827141517 * 61293342755901000708051449380889665839074731469385381987436583340384908138437541113004577319655056475900018700128250345344372395264574264225846563761 := rfl
  have hBridge31 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) = N3.frac (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125) (153590521872041123688096356449083570715893957682074336942443354038149657787067573361842426660248039749459743459229219564172856768208190595459016567778663510765437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2505827141517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (306803885965 : Int) * (306803885965 : Int) * (6279169663163259145061289 : Int) = (94128624443224723981225 : Int) * 2505827141517 * 2505827141517 := rfl
  have hBridge36 : (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) = N3.frac (94128624443224723981225) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082F04LogY ^ 2) = (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogY) := pow_two q11EdgeS004G032082F04LogY
  have hBridge38 : (q11EdgeS004G032082F04LogY ^ 2) = N3.frac (94128624443224723981225) (6279169663163259145061289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6279169663163259145061289 - (94128624443224723981225 : Int) * 1) * (6279169663163259145061289 : Int) = (6185041038720034421080064 : Int) * 1 * 6279169663163259145061289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2)) = N3.frac (6185041038720034421080064) (6279169663163259145061289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (153590521872041123688096356449083570715893957682074336942443354038149657787067573361842426660248039749459743459229219564172856768208190595459016567778663510765437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6279169663163259145061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (151288105258560240086886639274298113595953314645826149670847631324507293673885752685088828364191404428459527385897565968979202768345964818282337851694983006912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6185041038720034421080064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 6279169663163259145061289 * (151288105258560240086886639274298113595953314645826149670847631324507293673885752685088828364191404428459527385897565968979202768345964818282337851694983006912512 : Int) = (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 153590521872041123688096356449083570715893957682074336942443354038149657787067573361842426660248039749459743459229219564172856768208190595459016567778663510765437 * (6185041038720034421080064 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))) = N3.frac (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125) (151288105258560240086886639274298113595953314645826149670847631324507293673885752685088828364191404428459527385897565968979202768345964818282337851694983006912512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (151288105258560240086886639274298113595953314645826149670847631324507293673885752685088828364191404428459527385897565968979202768345964818282337851694983006912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * (75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 : Int) = (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 1 * 151288105258560240086886639274298113595953314645826149670847631324507293673885752685088828364191404428459527385897565968979202768345964818282337851694983006912512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2)))) = N3.frac (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125) (75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G032082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G032082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G032082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((703157756871 : Int) * 1099511627776 - (1406315513741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1406315513741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1406315513741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1406315513741 : Int) = (1 : Int) * 1099511627776 * (1406315513741 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) / q11EdgeS004G032082F04LogDown) = N3.frac (1) (1406315513741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22072814489390886811326508012993436387530121693150788303532060906398327271420377092834680382023015821881074171897329508532216033844214840 : Int) * 75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 - (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821) * (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) = (204781895183057872892825457963403714208523221863351004666265541531335181204951512383659085629090943993622592660572748522234127583461432674464726509556211060815265 : Int) * 89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 * 75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) = N3.frac (204781895183057872892825457963403714208523221863351004666265541531335181204951512383659085629090943993622592660572748522234127583461432674464726509556211060815265) (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((204781895183057872892825457963403714208523221863351004666265541531335181204951512383659085629090943993622592660572748522234127583461432674464726509556211060815265 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) * (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Int) = (294548730327540177633342949095208482004275875060715405130399349139397799699214554842006580177014479713732333852132454004791390135913677197701397291390889965242618963602013444561 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogK : Rat) * L2.lo)) = N3.frac (294548730327540177633342949095208482004275875060715405130399349139397799699214554842006580177014479713732333852132454004791390135913677197701397291390889965242618963602013444561) (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22072814489390886811326508012993436387530121693150788303532060906398327271420377092834680382023015821881074171897329508532216033844214840 : Int) * 75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 + (213398385253635311247233028625058346548030275391511166222733807645159224022790941181607872580917798783629922141901368916560057662615258365714111328125 : Int) * 89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821) * (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) = (204781895187752637368405434810842840838274505487407670724878787188235324973145015312160486335086317190402784233812606809355957699625753943042262193601921510034015 : Int) * 89687853183512302974258824620272146064441288559109853793199461227452324248867571472687994052135955968033436135967275319717521346115395821 * 75644052629280120043443319637149056797976657322913074835423815662253646836942876342544414182095702214229763692948782984489601384172982409141168925847491503456256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) = N3.frac (204781895187752637368405434810842840838274505487407670724878787188235324973145015312160486335086317190402784233812606809355957699625753943042262193601921510034015) (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1406315513741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((204781895187752637368405434810842840838274505487407670724878787188235324973145015312160486335086317190402784233812606809355957699625753943042262193601921510034015 : Int) * 1406315513741 + (1 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) * (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) = (204781895188344314393078665906171739677186713081852230765132445993861897619304469136234327975293888377601401500749028640480669210908054919384914386922815057578591 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 * 1406315513741 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) / q11EdgeS004G032082F04LogDown)) = N3.frac (204781895188344314393078665906171739677186713081852230765132445993861897619304469136234327975293888377601401500749028640480669210908054919384914386922815057578591) (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((204781895188344314393078665906171739677186713081852230765132445993861897619304469136234327975293888377601401500749028640480669210908054919384914386922815057578591 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816) * (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Int) = (294548730328044331982137278818316624100895755145568045685090246185991173525270202369129000766674628580654593337395472015887312475406361114658023797576051367874959422559839299119 : Int) * 832084578922081320477876516008639624777743230552043823189661972284790115206371639767988556003052724356527400622436612829385615225902806500552858184322406538018816 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) / q11EdgeS004G032082F04LogDown)) + ((q11EdgeS004G032082F04LogK : Rat) * L2.hi)) = N3.frac (294548730328044331982137278818316624100895755145568045685090246185991173525270202369129000766674628580654593337395472015887312475406361114658023797576051367874959422559839299119) (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4081214505731 : Int) * 79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 ≤ (294548730327540177633342949095208482004275875060715405130399349139397799699214554842006580177014479713732333852132454004791390135913677197701397291390889965242618963602013444561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73530950334261258768997363067641982128390346692571183862415791527072439096480528098723790808446393238915149944344404560736379356277106533324583683290376309775898660301843726336 rfl
  have hInt114 : (294548730327540177633342949095208482004275875060715405130399349139397799699214554842006580177014479713732333852132454004791390135913677197701397291390889965242618963602013444561 : Int) * 1099511627776 < ((4081214505731 : Int)+1) * 79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5822818865308569310023758530471995759501730806059704427003570758998395559888837571288545541332041929973647875025542188892223169996888532417227895872450851824101339698156273663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogK : Rat) * L2.lo))) = N3.frac (4081214505731) 1099511627776 := root129_rdn_cert (4081214505731 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4081214505739 : Int)-1) * 79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 < (294548730328044331982137278818316624100895755145568045685090246185991173525270202369129000766674628580654593337395472015887312475406361114658023797576051367874959422559839299119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72378134630475199109342190614477956531397621582174730065991626586694690605976740171165471668172876946090382083238378485019145248395158878446448494722575467917924539306652729343 rfl
  have hInt118 : (294548730328044331982137278818316624100895755145568045685090246185991173525270202369129000766674628580654593337395472015887312475406361114658023797576051367874959422559839299119 : Int) * 1099511627776 ≤ (4081214505739 : Int) * 79353769199569828079021121598113977887892077498630888289419362286070834656369365670012336349778435168888797819369946749628602526273995065741811579162827161600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6975634569094628969678930983636021356494455916456158223427735699376144050392625498846864681605558222798415736131568264609457277878836187295363084440251693682075460693347270656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) / q11EdgeS004G032082F04LogDown)) + ((q11EdgeS004G032082F04LogK : Rat) * L2.hi))) = N3.frac (4081214505739) 1099511627776 := root129_rup_cert (4081214505739 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082F04LogPositive.lo = N3.frac (4081214505731) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G032082F04LogPositive.hi = N3.frac (4081214505739) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4081214505731 : Int) * 1099511627776 = (4081214505731 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogK : Rat) * L2.lo))) = q11EdgeS004G032082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4081214505739 : Int) * 1099511627776 = (4081214505739 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F04LogY * q11EdgeS004G032082F04LogP6) / ((1 : Rat) - (q11EdgeS004G032082F04LogY ^ 2))))) + ((q11EdgeS004G032082F04LogUp - q11EdgeS004G032082F04LogDown) / q11EdgeS004G032082F04LogDown)) + ((q11EdgeS004G032082F04LogK : Rat) * L2.hi))) = q11EdgeS004G032082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082F04LogValue : QI := ⟨((4081214505731 : Rat) / 1099511627776), ((4081214505739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F04LogValue_exact : logI q11EdgeS004G032082F04LogArgument = q11EdgeS004G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082F04LogArgument q11EdgeS004G032082F04LogK q11EdgeS004G032082F04LogPositive q11EdgeS004G032082F04LogValue q11EdgeS004G032082F04LogK_exact q11EdgeS004G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04LogArgument = N3.frac (6695041902377911096992704239346510195130761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (6695041902377911096992704239346510195130761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6695041902377911096992704239346510195130760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F04LogPositive.lo = N3.frac (4081214505731) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082F04LogPositive.hi = N3.frac (4081214505739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082F04LogValue.lo = N3.frac (4081214505731) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082F04LogValue.hi = N3.frac (4081214505739) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4081214505731 : Int) * 1099511627776 = (4081214505731 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082F04LogPositive.lo = q11EdgeS004G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4081214505739 : Int) * 1099511627776 = (4081214505739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082F04LogPositive.hi = q11EdgeS004G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082F04AtanMagnitude : Rat := ((28743767129653986821 : Rat) / 4361502512500000000)
def q11EdgeS004G032082F04AtanReduced : Rat := ((4361502512500000000 : Rat) / 28743767129653986821)
def q11EdgeS004G032082F04AtanRatio : Rat := ((-11297757079653986821 : Rat) / 119336571031115947284)
def q11EdgeS004G032082F04AtanDown : Rat := ((-52046137951 : Rat) / 549755813888)
def q11EdgeS004G032082F04AtanUp : Rat := ((-104092275901 : Rat) / 1099511627776)
def q11EdgeS004G032082F04AtanIndex : Nat := 1
theorem q11EdgeS004G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082F04AtanArgument = q11EdgeS004G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082F04AtanArgument = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4361502512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361502512499999999 rfl
  have hInt5 : (0 : Int) * 4361502512500000000 ≤ (28743767129653986821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28743767129653986821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082F04AtanMagnitude = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hInt8 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28743767129653986821 : Int) * 4361502512500000000 = (28743767129653986821 : Int) * 4361502512500000000 := rfl
  have hBridge11 : q11EdgeS004G032082F04AtanArgument = q11EdgeS004G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082F04AtanMagnitude = q11EdgeS004G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G032082F04AtanMagnitude = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4361502512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361502512499999999 rfl
  have hInt5 : (1 : Int) * 4361502512500000000 < (28743767129653986821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382264617153986820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4361502512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4361502512500000000 * (28743767129653986821 : Int) = (4361502512500000000 : Int) * 1 * (28743767129653986821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082F04AtanMagnitude) = N3.frac (4361502512500000000) (28743767129653986821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082F04AtanReduced = N3.frac (4361502512500000000) (28743767129653986821) := rfl
  have hInt14 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4361502512500000000 : Int) * 28743767129653986821 = (4361502512500000000 : Int) * 28743767129653986821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082F04AtanMagnitude) = q11EdgeS004G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082F04AtanIndex_exact : atIdx q11EdgeS004G032082F04AtanReduced = q11EdgeS004G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G032082F04AtanReduced = N3.frac (4361502512500000000) (28743767129653986821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (28743767129653986821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28743767129653986820 rfl
  have hInt12 : (1 : Int) * 28743767129653986821 ≤ (4361502512500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6148252970346013179 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (28743767129653986821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28743767129653986820 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4361502512500000000 : Int) * 8 < (3 : Int) * 28743767129653986821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51339281288961960462 rfl
  have hBridge25 : q11EdgeS004G032082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G032082F04AtanIndex]
theorem q11EdgeS004G032082F04AtanRatio_exact : (q11EdgeS004G032082F04AtanReduced - (q11EdgeS004G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082F04AtanReduced * ((q11EdgeS004G032082F04AtanIndex : Rat) / 4)) = q11EdgeS004G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G032082F04AtanReduced = N3.frac (4361502512500000000) (28743767129653986821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G032082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G032082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114975068518615947284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4361502512500000000 : Int) * 4 - (1 : Int) * 28743767129653986821) * (114975068518615947284 : Int) = (-11297757079653986821 : Int) * 28743767129653986821 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082F04AtanReduced - ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11297757079653986821) (114975068518615947284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4361502512500000000 : Int) * (1 : Int) * (28743767129653986821 : Int) = (1090375628125000000 : Int) * 28743767129653986821 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082F04AtanReduced * ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1090375628125000000) (28743767129653986821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 28743767129653986821 + (1090375628125000000 : Int) * 1) * (28743767129653986821 : Int) = (29834142757778986821 : Int) * 1 * 28743767129653986821 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082F04AtanReduced * ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29834142757778986821) (28743767129653986821) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114975068518615947284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28743767129653986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119336571031115947284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29834142757778986821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-11297757079653986821 : Int) * 28743767129653986821 * (119336571031115947284 : Int) = (-11297757079653986821 : Int) * 114975068518615947284 * (29834142757778986821 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F04AtanReduced - ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F04AtanReduced * ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11297757079653986821) (119336571031115947284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082F04AtanRatio = N3.frac (-11297757079653986821) (119336571031115947284) := rfl
  have hInt35 : (119336571031115947284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (119336571031115947284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11297757079653986821 : Int) * 119336571031115947284 = (-11297757079653986821 : Int) * 119336571031115947284 := rfl
  have hBridge38 : ((q11EdgeS004G032082F04AtanReduced - ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F04AtanReduced * ((q11EdgeS004G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082F04AtanDown_exact : rdn q11EdgeS004G032082F04AtanRatio = q11EdgeS004G032082F04AtanDown := by
  have hBridge1 : q11EdgeS004G032082F04AtanRatio = N3.frac (-11297757079653986821) (119336571031115947284) := rfl
  have hInt2 : 0 < (119336571031115947284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-104092275902 : Int) * 119336571031115947284 ≤ (-11297757079653986821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101358671232454010072 rfl
  have hInt4 : (-11297757079653986821 : Int) * 1099511627776 < ((-104092275902 : Int)+1) * 119336571031115947284 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17977899798661937211 rfl
  have hBridge5 : (rdn q11EdgeS004G032082F04AtanRatio) = N3.frac (-104092275902) 1099511627776 := root129_rdn_cert (-104092275902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104092275902 : Int) * 549755813888 = (-52046137951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082F04AtanRatio) = q11EdgeS004G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082F04AtanUp_exact : rup q11EdgeS004G032082F04AtanRatio = q11EdgeS004G032082F04AtanUp := by
  have hBridge1 : q11EdgeS004G032082F04AtanRatio = N3.frac (-11297757079653986821) (119336571031115947284) := rfl
  have hInt2 : 0 < (119336571031115947284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-104092275901 : Int)-1) * 119336571031115947284 < (-11297757079653986821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101358671232454010071 rfl
  have hInt4 : (-11297757079653986821 : Int) * 1099511627776 ≤ (-104092275901 : Int) * 119336571031115947284 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17977899798661937212 rfl
  have hBridge5 : (rup q11EdgeS004G032082F04AtanRatio) = N3.frac (-104092275901) 1099511627776 := root129_rup_cert (-104092275901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F04AtanUp = N3.frac (-104092275901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104092275901 : Int) * 1099511627776 = (-104092275901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082F04AtanRatio) = q11EdgeS004G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082F04AtanH0 : Rat := ((8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G032082F04AtanH1 : Rat := ((9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G032082F04AtanH2 : Rat := ((19010009434973122591040685633168286436921613714416856149068535093713085317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G032082F04AtanH3 : Rat := ((8980464927209283652178043258196548961337043055039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G032082F04AtanH4 : Rat := ((3300166799659699528136375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F04AtanP1 : Rat := ((2708800475614522478401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G032082F04AtanP2 : Rat := ((7337600016689463188159249957410107511516801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G032082F04AtanP3 : Rat := ((19876094415077545959352018541846106277898691482425646201271115201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G032082F04AtanP4 : Rat := ((53840374004921210457412806483907525700809832849298993722360219299057617064851705273601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G032082F04AtanP5 : Rat := ((145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G032082F04AtanP6 : Rat := ((395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G032082F04AtanH6_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 6 0 = q11EdgeS004G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082F04AtanH5_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 5 1 = q11EdgeS004G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2708800475614522478401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH6)) = q11EdgeS004G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 5 0 q11EdgeS004G032082F04AtanH6 q11EdgeS004G032082F04AtanH5 q11EdgeS004G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fb80649350ab4ac : q11EdgeS004G032082F04AtanH4 = N3.frac (3300166799659699528136375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanH4_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 4 2 = q11EdgeS004G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH4 = N3.frac (3300166799659699528136375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fb80649350ab4ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2708800475614522478401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2708800475614522478401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH5) = N3.frac (-2708800475614522478401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2708800475614522478401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300166799659699528136375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH5)) = N3.frac (3300166799659699528136375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300166799659699528136375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300166799659699528136375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH5)) = q11EdgeS004G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 4 1 q11EdgeS004G032082F04AtanH5 q11EdgeS004G032082F04AtanH4 q11EdgeS004G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e62d9335974d9de : q11EdgeS004G032082F04AtanH3 = N3.frac (8980464927209283652178043258196548961337043055039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanH3_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 3 3 = q11EdgeS004G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH3 = N3.frac (8980464927209283652178043258196548961337043055039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e62d9335974d9de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH4 = N3.frac (3300166799659699528136375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fb80649350ab4ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2708800475614522478401 : Int) * (3300166799659699528136375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8939493396525450601036663462207460397719936375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH4) = N3.frac (-8939493396525450601036663462207460397719936375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8939493396525450601036663462207460397719936375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8980464927209283652178043258196548961337043055039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH4)) = N3.frac (8980464927209283652178043258196548961337043055039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8980464927209283652178043258196548961337043055039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8980464927209283652178043258196548961337043055039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH4)) = q11EdgeS004G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 3 2 q11EdgeS004G032082F04AtanH4 q11EdgeS004G032082F04AtanH3 q11EdgeS004G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d922eeed68625355 : q11EdgeS004G032082F04AtanH2 = N3.frac (19010009434973122591040685633168286436921613714416856149068535093713085317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanH2_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 2 4 = q11EdgeS004G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH2 = N3.frac (19010009434973122591040685633168286436921613714416856149068535093713085317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d922eeed68625355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH3 = N3.frac (8980464927209283652178043258196548961337043055039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e62d9335974d9de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2708800475614522478401 : Int) * (8980464927209283652178043258196548961337043055039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24326287666064045545691523412725623454572071287891076368396410931712639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH3) = N3.frac (-24326287666064045545691523412725623454572071287891076368396410931712639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24326287666064045545691523412725623454572071287891076368396410931712639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19010009434973122591040685633168286436921613714416856149068535093713085317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH3)) = N3.frac (19010009434973122591040685633168286436921613714416856149068535093713085317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19010009434973122591040685633168286436921613714416856149068535093713085317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19010009434973122591040685633168286436921613714416856149068535093713085317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH3)) = q11EdgeS004G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 2 3 q11EdgeS004G032082F04AtanH3 q11EdgeS004G032082F04AtanH2 q11EdgeS004G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e6cce45cd6467c51 : q11EdgeS004G032082F04AtanH1 = N3.frac (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanH1_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 1 5 = q11EdgeS004G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH1 = N3.frac (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e6cce45cd6467c51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH2 = N3.frac (19010009434973122591040685633168286436921613714416856149068535093713085317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d922eeed68625355
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2708800475614522478401 : Int) * (19010009434973122591040685633168286436921613714416856149068535093713085317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-51494322598891754199250316928920254948390214078510237897351316534580467913800135557607202738117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH2) = N3.frac (-51494322598891754199250316928920254948390214078510237897351316534580467913800135557607202738117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-51494322598891754199250316928920254948390214078510237897351316534580467913800135557607202738117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH2)) = N3.frac (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH2)) = q11EdgeS004G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 1 4 q11EdgeS004G032082F04AtanH2 q11EdgeS004G032082F04AtanH1 q11EdgeS004G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_343878c3c5114133 : q11EdgeS004G032082F04AtanH0 = N3.frac (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanH0_exact : hsum (-q11EdgeS004G032082F04AtanDown ^ 2) 0 6 = q11EdgeS004G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge8 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (-2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F04AtanH0 = N3.frac (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_343878c3c5114133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F04AtanH1 = N3.frac (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e6cce45cd6467c51
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2708800475614522478401 : Int) * (9585478437122401781606414021453238699606780580147794251512152812507074935510574220991303775432763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25965148549469911544996102949789664659364790978135725784955408149104419414484528177060983952387797620109634855095251963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH1) = N3.frac (-25965148549469911544996102949789664659364790978135725784955408149104419414484528177060983952387797620109634855095251963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25965148549469911544996102949789664659364790978135725784955408149104419414484528177060983952387797620109634855095251963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH1)) = N3.frac (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F04AtanDown ^ 2)) * q11EdgeS004G032082F04AtanH1)) = q11EdgeS004G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F04AtanDown ^ 2) 0 5 q11EdgeS004G032082F04AtanH1 q11EdgeS004G032082F04AtanH0 q11EdgeS004G032082F04AtanH1_exact hBridge33
theorem q11EdgeS004G032082F04AtanP0_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcd239e5ff421fb0 : q11EdgeS004G032082F04AtanP1 = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP1_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP1 = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcd239e5ff421fb0
  have hBridge2 : q11EdgeS004G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP0 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2708800475614522478401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2708800475614522478401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP0 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 0 q11EdgeS004G032082F04AtanP0 q11EdgeS004G032082F04AtanP1 q11EdgeS004G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5489b762da068af0 : q11EdgeS004G032082F04AtanP2 = N3.frac (7337600016689463188159249957410107511516801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP2_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP2 = N3.frac (7337600016689463188159249957410107511516801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5489b762da068af0
  have hBridge2 : q11EdgeS004G032082F04AtanP1 = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcd239e5ff421fb0
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2708800475614522478401 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7337600016689463188159249957410107511516801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP1 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (7337600016689463188159249957410107511516801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7337600016689463188159249957410107511516801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7337600016689463188159249957410107511516801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP1 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 1 q11EdgeS004G032082F04AtanP1 q11EdgeS004G032082F04AtanP2 q11EdgeS004G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_81dce489b1756bcf : q11EdgeS004G032082F04AtanP3 = N3.frac (19876094415077545959352018541846106277898691482425646201271115201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP3_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP3 = N3.frac (19876094415077545959352018541846106277898691482425646201271115201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81dce489b1756bcf
  have hBridge2 : q11EdgeS004G032082F04AtanP2 = N3.frac (7337600016689463188159249957410107511516801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5489b762da068af0
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7337600016689463188159249957410107511516801 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19876094415077545959352018541846106277898691482425646201271115201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP2 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (19876094415077545959352018541846106277898691482425646201271115201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19876094415077545959352018541846106277898691482425646201271115201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19876094415077545959352018541846106277898691482425646201271115201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP2 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 2 q11EdgeS004G032082F04AtanP2 q11EdgeS004G032082F04AtanP3 q11EdgeS004G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3da0615c0bddddd6 : q11EdgeS004G032082F04AtanP4 = N3.frac (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP4_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP4 = N3.frac (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3da0615c0bddddd6
  have hBridge2 : q11EdgeS004G032082F04AtanP3 = N3.frac (19876094415077545959352018541846106277898691482425646201271115201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81dce489b1756bcf
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19876094415077545959352018541846106277898691482425646201271115201 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP3 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP3 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 3 q11EdgeS004G032082F04AtanP3 q11EdgeS004G032082F04AtanP4 q11EdgeS004G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87f6609cbfa4d6b2 : q11EdgeS004G032082F04AtanP5 = N3.frac (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP5_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP5 = N3.frac (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87f6609cbfa4d6b2
  have hBridge2 : q11EdgeS004G032082F04AtanP4 = N3.frac (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3da0615c0bddddd6
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53840374004921210457412806483907525700809832849298993722360219299057617064851705273601 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP4 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP4 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 4 q11EdgeS004G032082F04AtanP4 q11EdgeS004G032082F04AtanP5 q11EdgeS004G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9936cc6ed1eb11d : q11EdgeS004G032082F04AtanP6 = N3.frac (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanP6_exact : (q11EdgeS004G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G032082F04AtanP6 = N3.frac (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9936cc6ed1eb11d
  have hBridge2 : q11EdgeS004G032082F04AtanP5 = N3.frac (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87f6609cbfa4d6b2
  have hBridge3 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52046137951 : Int) * (-52046137951 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2708800475614522478401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F04AtanDown ^ 2) = (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanDown) := pow_two q11EdgeS004G032082F04AtanDown
  have hBridge10 : (q11EdgeS004G032082F04AtanDown ^ 2) = N3.frac (2708800475614522478401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145842830711794347296155733895714022177276238323408980507493141316131582612585162892080254830739488317992001 : Int) * (2708800475614522478401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F04AtanP5 * (q11EdgeS004G032082F04AtanDown ^ 2)) = N3.frac (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F04AtanP5 * (q11EdgeS004G032082F04AtanDown ^ 2)) = q11EdgeS004G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F04AtanDown ^ 2) 5 q11EdgeS004G032082F04AtanP5 q11EdgeS004G032082F04AtanP6 q11EdgeS004G032082F04AtanP5_exact hBridge19
def q11EdgeS004G032082F04AtanSeries : QI := ⟨((-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199 : Rat) / (45045 * 2 ^ 507)), ((-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G032082F04AtanShifted : QI := ⟨((271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G032082F04AtanPositive : QI := ⟨((2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G032082F04AtanValue : QI := ⟨((1561534893581 : Rat) / 1099511627776), ((1561534893583 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_31f133f16ab198cd : q11EdgeS004G032082F04AtanSeries.lo = N3.frac (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd3b4ddc58ee3f23 : q11EdgeS004G032082F04AtanSeries.hi = N3.frac (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanSeries_exact : atser q11EdgeS004G032082F04AtanRatio = q11EdgeS004G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082F04AtanRatio q11EdgeS004G032082F04AtanDown q11EdgeS004G032082F04AtanUp q11EdgeS004G032082F04AtanH0 q11EdgeS004G032082F04AtanP6 q11EdgeS004G032082F04AtanSeries
    q11EdgeS004G032082F04AtanDown_exact q11EdgeS004G032082F04AtanUp_exact q11EdgeS004G032082F04AtanH0_exact q11EdgeS004G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04AtanDown = N3.frac (-52046137951) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082F04AtanUp = N3.frac (-104092275901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F04AtanH0 = N3.frac (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_343878c3c5114133
  have hBridge7 : q11EdgeS004G032082F04AtanP6 = N3.frac (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9936cc6ed1eb11d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-52046137951 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52046137950 rfl
  have hBridge11 : q11EdgeS004G032082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-52046137951 : Int) * (8711823745562969798570003829658058132755118189640281727299258137176426840632736897010166700730891094885168188275344264197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-453416780466367850293621101848981598736150352999327481845521751667443592972830516668478815555746490451550894030815308346413652240347 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) = N3.frac (-453416780466367850293621101848981598736150352999327481845521751667443592972830516668478815555746490451550894030815308346413652240347) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082F04AtanDown) = N3.frac (52046137951) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-52046137951) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (52046137951 : Int) * (395059129197076813844170958892939498471227632356571522176070785932984740096570541408935680937749625650215366475751506254213270401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) = N3.frac (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat)) = N3.frac (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-453416780466367850293621101848981598736150352999327481845521751667443592972830516668478815555746490451550894030815308346413652240347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) - (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat))) = N3.frac (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-453416780466367850293621101848981598736150352999327481845521751667443592972830516668478815555746490451550894030815308346413652240347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20561301936992991719277268343769879377330266957953232664573835835809114024243991460172224354172238060089717036456983590902823146265311088351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1781478572095001700168034411274606587990198337163267954389607540484738420139465423957189113946849262986863702859848966381118902246550058038520824142615033769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) + (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat))) = N3.frac (-1781478572095001700168034411274606587990198337163267954389607540484738420139465423957189113946849262986863702859848966381118902246550058038520824142615033769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-104092275901 : Int) * 549755813888 - (-52046137951 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G032082F04AtanUp - q11EdgeS004G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1781478572095001700168034411274606587990198337163267954389607540484738420139465423957189113946849262986863702859848966381118902246550058038520824142615033769 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) + (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F04AtanUp - q11EdgeS004G032082F04AtanDown)) = N3.frac (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082F04AtanSeries.lo = N3.frac (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31f133f16ab198cd
  have hBridge53 : q11EdgeS004G032082F04AtanSeries.hi = N3.frac (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd3b4ddc58ee3f23
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) - (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat))) = q11EdgeS004G032082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082F04AtanDown * q11EdgeS004G032082F04AtanH0) + (((-q11EdgeS004G032082F04AtanDown) * q11EdgeS004G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F04AtanUp - q11EdgeS004G032082F04AtanDown)) = q11EdgeS004G032082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_25e28230df1dd69a : q11EdgeS004G032082F04AtanShifted.lo = N3.frac (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_848208af406f43e6 : q11EdgeS004G032082F04AtanShifted.hi = N3.frac (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanShifted_exact : atanS q11EdgeS004G032082F04AtanReduced = q11EdgeS004G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082F04AtanReduced q11EdgeS004G032082F04AtanRatio q11EdgeS004G032082F04AtanIndex q11EdgeS004G032082F04AtanSeries q11EdgeS004G032082F04AtanShifted
    q11EdgeS004G032082F04AtanIndex_exact q11EdgeS004G032082F04AtanRatio_exact q11EdgeS004G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082F04AtanSeries.lo = N3.frac (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31f133f16ab198cd
  have hBridge9 : q11EdgeS004G032082F04AtanSeries.hi = N3.frac (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd3b4ddc58ee3f23
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1781478572095144189990457772707221179459820662427352853139626156387103916821807581117377124807668256501638116469605388120181549142835014602924442748457306199 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G032082F04AtanSeries.lo) = N3.frac (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1781478572077836274942328372448607558789022412328985043826089031513736134342794907602802353405062252682604059812864786191621372787525954759166143867758852009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G032082F04AtanSeries.hi) = N3.frac (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082F04AtanShifted.lo = N3.frac (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25e28230df1dd69a
  have hBridge21 : q11EdgeS004G032082F04AtanShifted.hi = N3.frac (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_848208af406f43e6
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G032082F04AtanSeries.lo) = q11EdgeS004G032082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G032082F04AtanSeries.hi) = q11EdgeS004G032082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_48b2e67dd24618ff : q11EdgeS004G032082F04AtanPositive.lo = N3.frac (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a5c3fd461dd6b3f : q11EdgeS004G032082F04AtanPositive.hi = N3.frac (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F04AtanPositive_exact : atanP q11EdgeS004G032082F04AtanMagnitude = q11EdgeS004G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082F04AtanMagnitude q11EdgeS004G032082F04AtanReduced q11EdgeS004G032082F04AtanShifted q11EdgeS004G032082F04AtanPositive
    q11EdgeS004G032082F04AtanReduced_exact q11EdgeS004G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04AtanMagnitude = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4361502512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361502512499999999 rfl
  have hInt7 : (1 : Int) * 4361502512500000000 < (28743767129653986821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24382264617153986820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082F04AtanShifted.lo = N3.frac (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25e28230df1dd69a
  have hBridge24 : q11EdgeS004G032082F04AtanShifted.hi = N3.frac (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_848208af406f43e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (271048255856529588062563633364591527503097570407449558067506595160730827219107060599549411480335774139614035491772062481456127208119148693551826319660347746946955318661799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F04AtanShifted.hi) = N3.frac (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (271048255854878976653769557444354926763838542225312144519103200751536424051360036293099263832619019556049126186981698002884352804446005177602337884019777819950503084158297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F04AtanShifted.lo) = N3.frac (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082F04AtanPositive.lo = N3.frac (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48b2e67dd24618ff
  have hBridge46 : q11EdgeS004G032082F04AtanPositive.hi = N3.frac (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a5c3fd461dd6b3f
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F04AtanShifted.hi) = q11EdgeS004G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F04AtanShifted.lo) = q11EdgeS004G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082F04AtanValue_exact : atanI q11EdgeS004G032082F04AtanArgument = q11EdgeS004G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082F04AtanArgument q11EdgeS004G032082F04AtanMagnitude q11EdgeS004G032082F04AtanPositive q11EdgeS004G032082F04AtanValue
    q11EdgeS004G032082F04AtanMagnitude_exact q11EdgeS004G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04AtanArgument = N3.frac (28743767129653986821) (4361502512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4361502512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361502512499999999 rfl
  have hInt7 : (0 : Int) * 4361502512500000000 ≤ (28743767129653986821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28743767129653986821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F04AtanPositive.lo = N3.frac (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48b2e67dd24618ff
  have hBridge10 : q11EdgeS004G032082F04AtanPositive.hi = N3.frac (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a5c3fd461dd6b3f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1561534893581 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 396375705208158663323318304382524032961171332695353611436427204912098412013849107662428071029235859481696539762950764084420690771151694215738341734134951962030907857043456 rfl
  have hInt13 : (2556267781553199041084527263591633870071296083636975070580904333388172633985080152853649556744748131071161944244293989082292556319680179359073145845697921801818293672078681 : Int) * 1099511627776 < ((1561534893581 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1403549586938834873477757499982700622942132390009844794841342078240859923667896074524057540650700087281751832875305380918145121254109628173021222783241048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G032082F04AtanPositive.lo) = N3.frac (1561534893581) 1099511627776 := root129_rdn_cert (1561534893581 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1561534893583 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 411316859865170041985978585456509489531516826606502376934300118875036962705752588089246041084204727817157383125949760405300787431401338274941189970178342237953751030693887 rfl
  have hInt17 : (2556267781554849652502320965972605438494560490840938607408824246410893029184216023575864496070873611565659281607484033294681572586544603600035463341464798340758543729169063 : Int) * 1099511627776 ≤ (1561534893583 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1388608432281823494815097218908715166371786896098696029343469164277921372975992594097239570595731218946290989512306384597265024593859984113818374547197657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G032082F04AtanPositive.hi) = N3.frac (1561534893583) 1099511627776 := root129_rup_cert (1561534893583 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082F04AtanValue.lo = N3.frac (1561534893581) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082F04AtanValue.hi = N3.frac (1561534893583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1561534893581 : Int) * 1099511627776 = (1561534893581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082F04AtanPositive.lo) = q11EdgeS004G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1561534893583 : Int) * 1099511627776 = (1561534893583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082F04AtanPositive.hi) = q11EdgeS004G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082F04 : EV := ⟨⟨((3725658871069 : Rat) / 549755813888), ((3725658871083 : Rat) / 549755813888)⟩, ⟨((4081214505731 : Rat) / 2199023255552), ((4081214505739 : Rat) / 2199023255552)⟩, ⟨((1561534893581 : Rat) / 1099511627776), ((1561534893583 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082F04AtU_exact : edge q11EdgeS004G032082F04U q11EdgeS004G032082Y = q11EdgeS004G032082F04 := by
  refine q11Edge082_exact q11EdgeS004G032082F04U q11EdgeS004G032082Y q11EdgeS004G032082F04LogArgument q11EdgeS004G032082F04AtanArgument q11EdgeS004G032082F04LogValue q11EdgeS004G032082F04AtanValue q11EdgeS004G032082F04
    q11EdgeS004G032082F04LogArgument_exact q11EdgeS004G032082F04AtanArgument_exact q11EdgeS004G032082F04LogValue_exact q11EdgeS004G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F04U = N3.frac (2558195274539204827069) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (2558195274539204827069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2558195274539204827069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082F04LogValue.lo = N3.frac (4081214505731) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082F04LogValue.hi = N3.frac (4081214505739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4081214505731 : Int) * (2199023255552 : Int) = (4081214505731 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) = N3.frac (4081214505731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4081214505739 : Int) * (2199023255552 : Int) = (4081214505739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) = N3.frac (4081214505739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082F04AtanValue.lo = N3.frac (1561534893581) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082F04AtanValue.hi = N3.frac (1561534893583) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4081214505731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1882191250179 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (1882191250179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2558195274539204827069 : Int) * (1882191250179 : Int) * (889385433519327007098860994560000 : Int) = (4815012761986956061609552610295351 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (4815012761986956061609552610295351) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1561534893581 : Int) * (2779329479747896897183940608 : Int) = (3788417588701160589883515625 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.lo) = N3.frac (3788417588701160589883515625) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4815012761986956061609552610295351 : Int) * 2779329479747896897183940608 + (3788417588701160589883515625 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (6027306390371327450372277610295351 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.lo)) = N3.frac (6027306390371327450372277610295351) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4081214505739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1882191250187 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (1882191250187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2558195274539204827069 : Int) * (1882191250187 : Int) * (889385433519327007098860994560000 : Int) = (4815012762007421623805866248911903 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (4815012762007421623805866248911903) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1561534893583 : Int) * (2779329479747896897183940608 : Int) = (3788417588706012761428671875 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.hi) = N3.frac (3788417588706012761428671875) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4815012762007421623805866248911903 : Int) * 2779329479747896897183940608 + (3788417588706012761428671875 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (6027306390393345707463041248911903 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.hi)) = N3.frac (6027306390393345707463041248911903) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7451317742138 : Int) * 889385433519327007098860994560000 ≤ (6027306390371327450372277610295351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207120315564808744064453365989376 rfl
  have hInt80 : (6027306390371327450372277610295351 : Int) * 1099511627776 < ((7451317742138 : Int)+1) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682265117954518263034407628570623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.lo))) = N3.frac (7451317742138) 1099511627776 := root129_rdn_cert (7451317742138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7451317742166 : Int)-1) * 889385433519327007098860994560000 < (6027306390393345707463041248911903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403043305198962022552908729417727 rfl
  have hInt84 : (6027306390393345707463041248911903 : Int) * 1099511627776 ≤ (7451317742166 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486342128320364984545952265142272 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.hi))) = N3.frac (7451317742166) 1099511627776 := root129_rup_cert (7451317742166 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082F04.g.lo = N3.frac (3725658871069) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7451317742138 : Int) * 549755813888 = (3725658871069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.lo))) = q11EdgeS004G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082F04.g.hi = N3.frac (3725658871083) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7451317742166 : Int) * 549755813888 = (3725658871083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F04AtanValue.hi))) = q11EdgeS004G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082F04.l.lo = N3.frac (4081214505731) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4081214505731 : Int) * 2199023255552 = (4081214505731 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.lo) = q11EdgeS004G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082F04.l.hi = N3.frac (4081214505739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4081214505739 : Int) * 2199023255552 = (4081214505739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F04LogValue.hi) = q11EdgeS004G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082F04.a.lo = N3.frac (1561534893581) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1561534893581 : Int) * 1099511627776 = (1561534893581 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082F04AtanValue.lo = q11EdgeS004G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082F04.a.hi = N3.frac (1561534893583) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1561534893583 : Int) * 1099511627776 = (1561534893583 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082F04AtanValue.hi = q11EdgeS004G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082F04_exact : edge (q11EdgeS004G032082X + frequencyEdge 4) q11EdgeS004G032082Y = q11EdgeS004G032082F04 := by
  rw [q11EdgeS004G032082F04U_exact]
  exact q11EdgeS004G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
