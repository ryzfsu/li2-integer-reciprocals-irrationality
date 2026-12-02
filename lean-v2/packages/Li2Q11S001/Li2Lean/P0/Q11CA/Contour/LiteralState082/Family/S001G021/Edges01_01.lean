/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P01U : Rat := ((8120918776973107783 : Rat) / 4008913219777022500)
def q11EdgeS001G021082P01LogArgument : Rat := ((66136289045525131478019805973335175089 : Rat) / 16071385203702973505024618965506250000)
def q11EdgeS001G021082P01AtanArgument : Rat := ((8120918776973107783 : Rat) / 432397113000000000)
theorem q11EdgeS001G021082P01U_exact : q11EdgeS001G021082X - pinnedEdge 1 = q11EdgeS001G021082P01U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (12 : Int) * 8017826439554045000) * (4008913219777022500 : Int) = (8120918776973107783 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 1) = N3.frac (8120918776973107783) (4008913219777022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P01U = N3.frac (8120918776973107783) (4008913219777022500) := rfl
  have hInt9 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8120918776973107783 : Int) * 4008913219777022500 = (8120918776973107783 : Int) * 4008913219777022500 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 1) = q11EdgeS001G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P01LogArgument_exact : q11EdgeS001G021082P01U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P01LogArgument := by
  have hBridge1 : q11EdgeS001G021082P01U = N3.frac (8120918776973107783) (4008913219777022500) := rfl
  have hInt2 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8120918776973107783 : Int) * (8120918776973107783 : Int) * (16071385203702973505024618965506250000 : Int) = (65949321782194396709019805973335175089 : Int) * 4008913219777022500 * 4008913219777022500 := rfl
  have hBridge6 : (q11EdgeS001G021082P01U * q11EdgeS001G021082P01U) = N3.frac (65949321782194396709019805973335175089) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01U ^ 2) = (q11EdgeS001G021082P01U * q11EdgeS001G021082P01U) := pow_two q11EdgeS001G021082P01U
  have hBridge8 : (q11EdgeS001G021082P01U ^ 2) = N3.frac (65949321782194396709019805973335175089) (16071385203702973505024618965506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((65949321782194396709019805973335175089 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 16071385203702973505024618965506250000) * (16071385203702973505024618965506250000 : Int) = (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P01U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P01LogArgument = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := rfl
  have hInt23 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 = (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P01U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P01AtanArgument_exact : q11EdgeS001G021082P01U / q11EdgeS001G021082Y = q11EdgeS001G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P01U = N3.frac (8120918776973107783) (4008913219777022500) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8120918776973107783 : Int) * 1603565287910809 * (432397113000000000 : Int) = (8120918776973107783 : Int) * 4008913219777022500 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P01U / q11EdgeS001G021082Y) = N3.frac (8120918776973107783) (432397113000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P01AtanArgument = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hInt10 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8120918776973107783 : Int) * 432397113000000000 = (8120918776973107783 : Int) * 432397113000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P01U / q11EdgeS001G021082Y) = q11EdgeS001G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P01LogK : Int := 2
def q11EdgeS001G021082P01LogDown : Rat := ((70697875741 : Rat) / 68719476736)
def q11EdgeS001G021082P01LogUp : Rat := ((1131166011857 : Rat) / 1099511627776)
def q11EdgeS001G021082P01LogY : Rat := ((1978399005 : Rat) / 139417352477)
theorem q11EdgeS001G021082P01LogK_exact : logRed q11EdgeS001G021082P01LogArgument = q11EdgeS001G021082P01LogK := by
  have hBridge1 : q11EdgeS001G021082P01LogArgument = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := rfl
  have hInt2 : (16071385203702973505024618965506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6812682910351015586301498065527672191 : Int) * 66136289045525131478019805973335175089 + (28035266433080721297310760429066184013 : Int) * 16071385203702973505024618965506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P01LogArgument.num = (66136289045525131478019805973335175089 : Int) ∧ q11EdgeS001G021082P01LogArgument.den = (16071385203702973505024618965506250000 : Nat) := N3.canonical hInt2 (-6812682910351015586301498065527672191) (28035266433080721297310760429066184013) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 66136289045525131478019805973335175089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66136289045525131478019805973335175089 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66136289045525131478019805973335175089 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16071385203702973505024618965506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16071385203702973505024618965506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16071385203702973505024618965506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66136289045525131478019805973335175089 : Int) * 1 * (64285540814811894020098475862025000000 : Int) = (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P01LogArgument / pow2z (2 : Int)) = N3.frac (66136289045525131478019805973335175089) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66136289045525131478019805973335175089 : Int) * 3 ≤ (4 : Int) * 64285540814811894020098475862025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58733296122672181646334485528094474733 rfl
  have hBridge42 : (q11EdgeS001G021082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt45 : (2 : Int) * 64285540814811894020098475862025000000 ≤ (66136289045525131478019805973335175089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69837785506951606393862466195955525267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66136289045525131478019805973335175089 : Int) - (Nat.log2 16071385203702973505024618965506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G021082P01LogDown_exact : rdn (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK) = q11EdgeS001G021082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogArgument = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := rfl
  have hInt10 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66136289045525131478019805973335175089 : Int) * 1 * (64285540814811894020098475862025000000 : Int) = (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK) = N3.frac (66136289045525131478019805973335175089) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64285540814811894020098475862025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131166011856 : Int) * 64285540814811894020098475862025000000 ≤ (66136289045525131478019805973335175089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12491868565445581678545443575955672064 rfl
  have hInt18 : (66136289045525131478019805973335175089 : Int) * 1099511627776 < ((1131166011856 : Int)+1) * 64285540814811894020098475862025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51793672249366312341553032286069327935 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK)) = N3.frac (1131166011856) 1099511627776 := root129_rdn_cert (1131166011856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P01LogDown = N3.frac (70697875741) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131166011856 : Int) * 68719476736 = (70697875741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK)) = q11EdgeS001G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P01LogUp_exact : rup (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK) = q11EdgeS001G021082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogArgument = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := rfl
  have hInt10 : (16071385203702973505024618965506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66136289045525131478019805973335175089 : Int) * 1 * (64285540814811894020098475862025000000 : Int) = (66136289045525131478019805973335175089 : Int) * 16071385203702973505024618965506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK) = N3.frac (66136289045525131478019805973335175089) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64285540814811894020098475862025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131166011857 : Int)-1) * 64285540814811894020098475862025000000 < (66136289045525131478019805973335175089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12491868565445581678545443575955672063 rfl
  have hInt18 : (66136289045525131478019805973335175089 : Int) * 1099511627776 ≤ (1131166011857 : Int) * 64285540814811894020098475862025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51793672249366312341553032286069327936 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK)) = N3.frac (1131166011857) 1099511627776 := root129_rup_cert (1131166011857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P01LogUp = N3.frac (1131166011857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131166011857 : Int) * 1099511627776 = (1131166011857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P01LogArgument / pow2z q11EdgeS001G021082P01LogK)) = q11EdgeS001G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P01LogY_exact : logCoordinate q11EdgeS001G021082P01LogDown = q11EdgeS001G021082P01LogY := by
  have hBridge1 : q11EdgeS001G021082P01LogDown = N3.frac (70697875741) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70697875741 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (1978399005 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P01LogDown - (1 : Rat)) = N3.frac (1978399005) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70697875741 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139417352477 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P01LogDown + (1 : Rat)) = N3.frac (139417352477) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1978399005 : Int) * 68719476736 * (139417352477 : Int) = (1978399005 : Int) * 68719476736 * (139417352477 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P01LogDown - (1 : Rat)) / (q11EdgeS001G021082P01LogDown + (1 : Rat))) = N3.frac (1978399005) (139417352477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P01LogDown = ((q11EdgeS001G021082P01LogDown - (1 : Rat)) / (q11EdgeS001G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P01LogDown = N3.frac (1978399005) (139417352477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt23 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1978399005 : Int) * 139417352477 = (1978399005 : Int) * 139417352477 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P01LogDown = q11EdgeS001G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P01LogH0 : Rat := ((19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268 : Rat) / 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543)
def q11EdgeS001G021082P01LogH1 : Rat := ((999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687 : Rat) / 2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901)
def q11EdgeS001G021082P01LogH2 : Rat := ((51411644977138920880880329878673291411091075877581198616221954978848 : Rat) / 257021250315946744294023401871734686352373279956000550751912911931115)
def q11EdgeS001G021082P01LogH3 : Rat := ((377863854612138162037023875634487977054437141 : Rat) / 2644632709360492068341709322966197434384168887)
def q11EdgeS001G021082P01LogH4 : Rat := ((19440400586569409391004 : Rat) / 174934783545264522319761)
def q11EdgeS001G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P01LogP1 : Rat := ((3914062622984990025 : Rat) / 19437198171696058035529)
def q11EdgeS001G021082P01LogP2 : Rat := ((15319886216648140164760896449349500625 : Rat) / 377804672765784581191672760423742490626309841)
def q11EdgeS001G021082P01LogP3 : Rat := ((59962994028965414652240953356702736123345314604356265625 : Rat) / 7343464294741335551257811482049562467210665141600015735768940340889)
def q11EdgeS001G021082P01LogP4 : Rat := ((234698913691045665808732938573561795578357539463443882170093711936875390625 : Rat) / 142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281)
def q11EdgeS001G021082P01LogP5 : Rat := ((918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625 : Rat) / 2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649)
def q11EdgeS001G021082P01LogP6 : Rat := ((3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625 : Rat) / 53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321)
theorem q11EdgeS001G021082P01LogH6_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 6 0 = q11EdgeS001G021082P01LogH6 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P01LogH5_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 5 1 = q11EdgeS001G021082P01LogH5 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19437198171696058035529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH6)) = q11EdgeS001G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 5 0 q11EdgeS001G021082P01LogH6 q11EdgeS001G021082P01LogH5 q11EdgeS001G021082P01LogH6_exact hBridge32
theorem q11EdgeS001G021082P01LogH4_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 4 2 = q11EdgeS001G021082P01LogH4 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH4 = N3.frac (19440400586569409391004) (174934783545264522319761) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (1 : Int) * (19437198171696058035529 : Int) = (355823874816817275 : Int) * 19437198171696058035529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH5) = N3.frac (355823874816817275) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174934783545264522319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19437198171696058035529 + (355823874816817275 : Int) * 9) * (174934783545264522319761 : Int) = (19440400586569409391004 : Int) * 9 * 19437198171696058035529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH5)) = N3.frac (19440400586569409391004) (174934783545264522319761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174934783545264522319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174934783545264522319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19440400586569409391004 : Int) * 174934783545264522319761 = (19440400586569409391004 : Int) * 174934783545264522319761 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH5)) = q11EdgeS001G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 4 1 q11EdgeS001G021082P01LogH5 q11EdgeS001G021082P01LogH4 q11EdgeS001G021082P01LogH5_exact hBridge32
theorem q11EdgeS001G021082P01LogH3_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 3 3 = q11EdgeS001G021082P01LogH3 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH3 = N3.frac (377863854612138162037023875634487977054437141) (2644632709360492068341709322966197434384168887) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH4 = N3.frac (19440400586569409391004) (174934783545264522319761) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174934783545264522319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (19440400586569409391004 : Int) * (377804672765784581191672760423742490626309841 : Int) = (8454549479082977907302172963640918303900 : Int) * 19437198171696058035529 * 174934783545264522319761 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH4) = N3.frac (8454549479082977907302172963640918303900) (377804672765784581191672760423742490626309841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2644632709360492068341709322966197434384168887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377804672765784581191672760423742490626309841 + (8454549479082977907302172963640918303900 : Int) * 7) * (2644632709360492068341709322966197434384168887 : Int) = (377863854612138162037023875634487977054437141 : Int) * 7 * 377804672765784581191672760423742490626309841 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH4)) = N3.frac (377863854612138162037023875634487977054437141) (2644632709360492068341709322966197434384168887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2644632709360492068341709322966197434384168887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2644632709360492068341709322966197434384168887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (377863854612138162037023875634487977054437141 : Int) * 2644632709360492068341709322966197434384168887 = (377863854612138162037023875634487977054437141 : Int) * 2644632709360492068341709322966197434384168887 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH4)) = q11EdgeS001G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 3 2 q11EdgeS001G021082P01LogH4 q11EdgeS001G021082P01LogH3 q11EdgeS001G021082P01LogH4_exact hBridge32
theorem q11EdgeS001G021082P01LogH2_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 2 4 = q11EdgeS001G021082P01LogH2 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH2 = N3.frac (51411644977138920880880329878673291411091075877581198616221954978848) (257021250315946744294023401871734686352373279956000550751912911931115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH3 = N3.frac (377863854612138162037023875634487977054437141) (2644632709360492068341709322966197434384168887) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2644632709360492068341709322966197434384168887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51404250063189348858804680374346937270474655991200110150382582386223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (377863854612138162037023875634487977054437141 : Int) * (51404250063189348858804680374346937270474655991200110150382582386223 : Int) = (1478982789914404415129900865270828123283977276217693167874518525 : Int) * 19437198171696058035529 * 2644632709360492068341709322966197434384168887 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH3) = N3.frac (1478982789914404415129900865270828123283977276217693167874518525) (51404250063189348858804680374346937270474655991200110150382582386223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51404250063189348858804680374346937270474655991200110150382582386223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257021250315946744294023401871734686352373279956000550751912911931115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51404250063189348858804680374346937270474655991200110150382582386223 + (1478982789914404415129900865270828123283977276217693167874518525 : Int) * 5) * (257021250315946744294023401871734686352373279956000550751912911931115 : Int) = (51411644977138920880880329878673291411091075877581198616221954978848 : Int) * 5 * 51404250063189348858804680374346937270474655991200110150382582386223 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH3)) = N3.frac (51411644977138920880880329878673291411091075877581198616221954978848) (257021250315946744294023401871734686352373279956000550751912911931115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257021250315946744294023401871734686352373279956000550751912911931115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257021250315946744294023401871734686352373279956000550751912911931115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51411644977138920880880329878673291411091075877581198616221954978848 : Int) * 257021250315946744294023401871734686352373279956000550751912911931115 = (51411644977138920880880329878673291411091075877581198616221954978848 : Int) * 257021250315946744294023401871734686352373279956000550751912911931115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH3)) = q11EdgeS001G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 2 3 q11EdgeS001G021082P01LogH3 q11EdgeS001G021082P01LogH2 q11EdgeS001G021082P01LogH3_exact hBridge32
theorem q11EdgeS001G021082P01LogH1_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 1 5 = q11EdgeS001G021082P01LogH1 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH1 = N3.frac (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687) (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH2 = N3.frac (51411644977138920880880329878673291411091075877581198616221954978848) (257021250315946744294023401871734686352373279956000550751912911931115) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257021250315946744294023401871734686352373279956000550751912911931115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (51411644977138920880880329878673291411091075877581198616221954978848 : Int) * (999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967 : Int) = (40245679598238690438518440748015252602213573720809860275929615720599637251924073198240 : Int) * 19437198171696058035529 * 257021250315946744294023401871734686352373279956000550751912911931115 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH2) = N3.frac (40245679598238690438518440748015252602213573720809860275929615720599637251924073198240) (999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967 + (40245679598238690438518440748015252602213573720809860275929615720599637251924073198240 : Int) * 3) * (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 : Int) = (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687 : Int) * 3 * 999154595345630987381864322901512128249600385216793355492631684290154224261665378534116967 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH2)) = N3.frac (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687) (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687 : Int) * 2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 = (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687 : Int) * 2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH2)) = q11EdgeS001G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 1 4 q11EdgeS001G021082P01LogH2 q11EdgeS001G021082P01LogH1 q11EdgeS001G021082P01LogH2_exact hBridge32
theorem q11EdgeS001G021082P01LogH0_exact : hsum (q11EdgeS001G021082P01LogY ^ 2) 0 6 = q11EdgeS001G021082P01LogH0 := by
  have hBridge1 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt2 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge6 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge8 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P01LogH0 = N3.frac (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268) (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P01LogH1 = N3.frac (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687) (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901) := rfl
  have hInt19 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3914062622984990025 : Int) * (999275332384425703453179878223756174007407025937955785073459473137316023173421150753711687 : Int) * (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) = (1303742076185594338483122157217702009235078113597799142036165321742327730995595096042606240155896852473640725 : Int) * 19437198171696058035529 * 2997463786036892962145592968704536384748801155650380066477895052870462672784996135602350901 := rfl
  have hBridge23 : ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH1) = N3.frac (1303742076185594338483122157217702009235078113597799142036165321742327730995595096042606240155896852473640725) (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 + (1303742076185594338483122157217702009235078113597799142036165321742327730995595096042606240155896852473640725 : Int) * 1) * (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) = (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268 : Int) * 1 * 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH1)) = N3.frac (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268) (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268 : Int) * 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 = (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268 : Int) * 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P01LogY ^ 2) * q11EdgeS001G021082P01LogH1)) = q11EdgeS001G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 0 5 q11EdgeS001G021082P01LogH1 q11EdgeS001G021082P01LogH0 q11EdgeS001G021082P01LogH1_exact hBridge32
theorem q11EdgeS001G021082P01LogP0_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P01LogP0 := by
  have hBridge1 : q11EdgeS001G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P01LogP1_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P01LogP1 := by
  have hBridge1 : q11EdgeS001G021082P01LogP1 = N3.frac (3914062622984990025) (19437198171696058035529) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3914062622984990025 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 1 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP0 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914062622984990025 : Int) * 19437198171696058035529 = (3914062622984990025 : Int) * 19437198171696058035529 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP0 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 0 q11EdgeS001G021082P01LogP0 q11EdgeS001G021082P01LogP1 q11EdgeS001G021082P01LogP0_exact hBridge19
theorem q11EdgeS001G021082P01LogP2_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P01LogP2 := by
  have hBridge1 : q11EdgeS001G021082P01LogP2 = N3.frac (15319886216648140164760896449349500625) (377804672765784581191672760423742490626309841) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP1 = N3.frac (3914062622984990025) (19437198171696058035529) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3914062622984990025 : Int) * (3914062622984990025 : Int) * (377804672765784581191672760423742490626309841 : Int) = (15319886216648140164760896449349500625 : Int) * 19437198171696058035529 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP1 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (15319886216648140164760896449349500625) (377804672765784581191672760423742490626309841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15319886216648140164760896449349500625 : Int) * 377804672765784581191672760423742490626309841 = (15319886216648140164760896449349500625 : Int) * 377804672765784581191672760423742490626309841 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP1 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 1 q11EdgeS001G021082P01LogP1 q11EdgeS001G021082P01LogP2 q11EdgeS001G021082P01LogP1_exact hBridge19
theorem q11EdgeS001G021082P01LogP3_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P01LogP3 := by
  have hBridge1 : q11EdgeS001G021082P01LogP3 = N3.frac (59962994028965414652240953356702736123345314604356265625) (7343464294741335551257811482049562467210665141600015735768940340889) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP2 = N3.frac (15319886216648140164760896449349500625) (377804672765784581191672760423742490626309841) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (377804672765784581191672760423742490626309841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7343464294741335551257811482049562467210665141600015735768940340889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15319886216648140164760896449349500625 : Int) * (3914062622984990025 : Int) * (7343464294741335551257811482049562467210665141600015735768940340889 : Int) = (59962994028965414652240953356702736123345314604356265625 : Int) * 377804672765784581191672760423742490626309841 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP2 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (59962994028965414652240953356702736123345314604356265625) (7343464294741335551257811482049562467210665141600015735768940340889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7343464294741335551257811482049562467210665141600015735768940340889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7343464294741335551257811482049562467210665141600015735768940340889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59962994028965414652240953356702736123345314604356265625 : Int) * 7343464294741335551257811482049562467210665141600015735768940340889 = (59962994028965414652240953356702736123345314604356265625 : Int) * 7343464294741335551257811482049562467210665141600015735768940340889 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP2 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 2 q11EdgeS001G021082P01LogP2 q11EdgeS001G021082P01LogP3 q11EdgeS001G021082P01LogP2_exact hBridge19
theorem q11EdgeS001G021082P01LogP4_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P01LogP4 := by
  have hBridge1 : q11EdgeS001G021082P01LogP4 = N3.frac (234698913691045665808732938573561795578357539463443882170093711936875390625) (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP3 = N3.frac (59962994028965414652240953356702736123345314604356265625) (7343464294741335551257811482049562467210665141600015735768940340889) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (7343464294741335551257811482049562467210665141600015735768940340889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59962994028965414652240953356702736123345314604356265625 : Int) * (3914062622984990025 : Int) * (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 : Int) = (234698913691045665808732938573561795578357539463443882170093711936875390625 : Int) * 7343464294741335551257811482049562467210665141600015735768940340889 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP3 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (234698913691045665808732938573561795578357539463443882170093711936875390625) (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234698913691045665808732938573561795578357539463443882170093711936875390625 : Int) * 142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 = (234698913691045665808732938573561795578357539463443882170093711936875390625 : Int) * 142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP3 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 3 q11EdgeS001G021082P01LogP3 q11EdgeS001G021082P01LogP4 q11EdgeS001G021082P01LogP3_exact hBridge19
theorem q11EdgeS001G021082P01LogP5_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P01LogP5 := by
  have hBridge1 : q11EdgeS001G021082P01LogP5 = N3.frac (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625) (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP4 = N3.frac (234698913691045665808732938573561795578357539463443882170093711936875390625) (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234698913691045665808732938573561795578357539463443882170093711936875390625 : Int) * (3914062622984990025 : Int) * (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 : Int) = (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625 : Int) * 142736370763661569625980617557358875464228626459541907927518812041450603465952196933445281 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP4 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625) (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625 : Int) * 2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 = (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625 : Int) * 2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP4 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 4 q11EdgeS001G021082P01LogP4 q11EdgeS001G021082P01LogP5 q11EdgeS001G021082P01LogP4_exact hBridge19
theorem q11EdgeS001G021082P01LogP6_exact : (q11EdgeS001G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P01LogP6 := by
  have hBridge1 : q11EdgeS001G021082P01LogP6 = N3.frac (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625) (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321) := rfl
  have hBridge2 : q11EdgeS001G021082P01LogP5 = N3.frac (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625) (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649) := rfl
  have hBridge3 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hInt4 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge8 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge10 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge9.trans hBridge8
  have hInt11 : (2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918626245733301985501080908692085723864350214731526916851572120214176849490007408183603515625 : Int) * (3914062622984990025 : Int) * (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 : Int) = (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625 : Int) * 2774395124841973332229392875360199145701126899478533713911373744809453781904016200176196669416696711250675388649 * 19437198171696058035529 := rfl
  have hBridge15 : (q11EdgeS001G021082P01LogP5 * (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625) (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625 : Int) * 53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 = (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625 : Int) * 53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 := rfl
  have hBridge19 : (q11EdgeS001G021082P01LogP5 * (q11EdgeS001G021082P01LogY ^ 2)) = q11EdgeS001G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01LogY ^ 2) 5 q11EdgeS001G021082P01LogP5 q11EdgeS001G021082P01LogP6 q11EdgeS001G021082P01LogP5_exact hBridge19
def q11EdgeS001G021082P01LogPositive : QI := ⟨((1555454057627 : Rat) / 1099511627776), ((1555454057629 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P01LogPositive_exact : logPos q11EdgeS001G021082P01LogArgument q11EdgeS001G021082P01LogK = q11EdgeS001G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P01LogArgument q11EdgeS001G021082P01LogK q11EdgeS001G021082P01LogDown q11EdgeS001G021082P01LogUp q11EdgeS001G021082P01LogY q11EdgeS001G021082P01LogH0 q11EdgeS001G021082P01LogP6 q11EdgeS001G021082P01LogPositive
    q11EdgeS001G021082P01LogDown_exact q11EdgeS001G021082P01LogUp_exact q11EdgeS001G021082P01LogY_exact q11EdgeS001G021082P01LogH0_exact q11EdgeS001G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01LogDown = N3.frac (70697875741) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G021082P01LogUp = N3.frac (1131166011857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P01LogY = N3.frac (1978399005) (139417352477) := rfl
  have hBridge7 : q11EdgeS001G021082P01LogH0 = N3.frac (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268) (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543) := rfl
  have hBridge8 : q11EdgeS001G021082P01LogP6 = N3.frac (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625) (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70697875741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70697875740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139417352477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139417352476 rfl
  have hInt15 : (0 : Int) * 139417352477 ≤ (1978399005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1978399005 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G021082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1978399005 : Int) * (19422069615969998919944233249678611721917123374463333796521652378987918801059108996329419292157032875607201361268 : Int) * (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) = (38424603203275777973068745716652082000422173576500501992021309527545581463036134184524671779831278144853575943967256738340 : Int) * 139417352477 * 19420765873893813325605750127521394019907888296349735997379616213666176473328113401233376685916876978754727720543 := rfl
  have hBridge21 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0) = N3.frac (38424603203275777973068745716652082000422173576500501992021309527545581463036134184524671779831278144853575943967256738340) (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38424603203275777973068745716652082000422173576500501992021309527545581463036134184524671779831278144853575943967256738340 : Int) * (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) = (76849206406551555946137491433304164000844347153001003984042619055091162926072268369049343559662556289707151887934513476680 : Int) * 1 * 2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) = N3.frac (76849206406551555946137491433304164000844347153001003984042619055091162926072268369049343559662556289707151887934513476680) (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7518285375823862090602752219366339872941210052033262261248220686587720486430109457619484878541155173969034740144926603489875885879892389663015117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1978399005 : Int) * (3595560652917741970838667991340746960776906808249632684852802423785403185065622819208123068012558300195556640625 : Int) * (7518285375823862090602752219366339872941210052033262261248220686587720486430109457619484878541155173969034740144926603489875885879892389663015117 : Int) = (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 139417352477 * 53926467848140860737618669213587091067833275248814006792812557840118283100755553143478768906052543630164281333908597024676491525310321 := rfl
  have hBridge31 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) = N3.frac (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125) (7518285375823862090602752219366339872941210052033262261248220686587720486430109457619484878541155173969034740144926603489875885879892389663015117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139417352477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1978399005 : Int) * (1978399005 : Int) * (19437198171696058035529 : Int) = (3914062622984990025 : Int) * 139417352477 * 139417352477 := rfl
  have hBridge36 : (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) = N3.frac (3914062622984990025) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G021082P01LogY ^ 2) = (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogY) := pow_two q11EdgeS001G021082P01LogY
  have hBridge38 : (q11EdgeS001G021082P01LogY ^ 2) = N3.frac (3914062622984990025) (19437198171696058035529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19437198171696058035529 - (3914062622984990025 : Int) * 1) * (19437198171696058035529 : Int) = (19433284109073073045504 : Int) * 1 * 19437198171696058035529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2)) = N3.frac (19433284109073073045504) (19437198171696058035529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7518285375823862090602752219366339872941210052033262261248220686587720486430109457619484878541155173969034740144926603489875885879892389663015117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19437198171696058035529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7516771421008023575028572108585037420313661909639843835781063815233345637888487960821591735586894997785366525852057270917089187906794227647905792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19433284109073073045504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 19437198171696058035529 * (7516771421008023575028572108585037420313661909639843835781063815233345637888487960821591735586894997785366525852057270917089187906794227647905792 : Int) = (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 7518285375823862090602752219366339872941210052033262261248220686587720486430109457619484878541155173969034740144926603489875885879892389663015117 * (19433284109073073045504 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))) = N3.frac (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125) (7516771421008023575028572108585037420313661909639843835781063815233345637888487960821591735586894997785366525852057270917089187906794227647905792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7516771421008023575028572108585037420313661909639843835781063815233345637888487960821591735586894997785366525852057270917089187906794227647905792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * (3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 : Int) = (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 1 * 7516771421008023575028572108585037420313661909639843835781063815233345637888487960821591735586894997785366525852057270917089187906794227647905792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2)))) = N3.frac (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125) (3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G021082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G021082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G021082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1131166011857 : Int) * 68719476736 - (70697875741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131166011856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70697875741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1131166011856 : Int) = (1 : Int) * 1099511627776 * (70697875741 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) / q11EdgeS001G021082P01LogDown) = N3.frac (1) (1131166011856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((76849206406551555946137491433304164000844347153001003984042619055091162926072268369049343559662556289707151887934513476680 : Int) * 3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 - (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011) * (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) = (746716230827657475606945407010336727885408602015612932852214662192968730221161786516390805734733941933803686662085215699196252481044133943376485 : Int) * 2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 * 3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) = N3.frac (746716230827657475606945407010336727885408602015612932852214662192968730221161786516390805734733941933803686662085215699196252481044133943376485) (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G021082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((746716230827657475606945407010336727885408602015612932852214662192968730221161786516390805734733941933803686662085215699196252481044133943376485 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) * (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Int) = (17747077299368216447120361988911616488543057051475486383455120654250205098880250724274389637241337888743692799884727240063105921855618710905327821689252345006249 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogK : Rat) * L2.lo)) = N3.frac (17747077299368216447120361988911616488543057051475486383455120654250205098880250724274389637241337888743692799884727240063105921855618710905327821689252345006249) (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((76849206406551555946137491433304164000844347153001003984042619055091162926072268369049343559662556289707151887934513476680 : Int) * 3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 + (7113453618149611061953959769593882403157806456418799095328262886678629994857659045226645565673592668611380563233642578125 : Int) * 2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011) * (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) = (746716230827657475607044995360990822440275957452387247205858871483358593408496382196804306554661949160436859700004645996556811808929404939470235 : Int) * 2707591761213946704885616435066637888431898017684934176012569102035681469794870375333181003957387359670094715145106184835011 * 3758385710504011787514286054292518710156830954819921917890531907616672818944243980410795867793447498892683262926028635458544593953397113823952896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) = N3.frac (746716230827657475607044995360990822440275957452387247205858871483358593408496382196804306554661949160436859700004645996556811808929404939470235) (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131166011856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((746716230827657475607044995360990822440275957452387247205858871483358593408496382196804306554661949160436859700004645996556811808929404939470235 : Int) * 1131166011856 + (1 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) * (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) = (746716230850915511737710880074132194459098592075366244624186915319131977364863060072488666735892464191727710274778338298098145725556811741070747 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 * 1131166011856 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) / q11EdgeS001G021082P01LogDown)) = N3.frac (746716230850915511737710880074132194459098592075366244624186915319131977364863060072488666735892464191727710274778338298098145725556811741070747) (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G021082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((746716230850915511737710880074132194459098592075366244624186915319131977364863060072488666735892464191727710274778338298098145725556811741070747 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272) * (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Int) = (17747077299379306742999431733503735529794663990228542229533119715116390360603849547947032955639993750590461734974697536724196514681258949998208970177939650262871 : Int) * 26308699973528082512600002380047630971097816683739453425233723353316709732609707862875571074554132492248782840482200448209812157673779796767670272 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) / q11EdgeS001G021082P01LogDown)) + ((q11EdgeS001G021082P01LogK : Rat) * L2.hi)) = N3.frac (17747077299379306742999431733503735529794663990228542229533119715116390360603849547947032955639993750590461734974697536724196514681258949998208970177939650262871) (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555454057627 : Int) * 12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 ≤ (17747077299368216447120361988911616488543057051475486383455120654250205098880250724274389637241337888743692799884727240063105921855618710905327821689252345006249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3643829768300578023333851124967041175309264044269982101148895885467286054928756077758672526874690766716469485845388517026832331754880256578123902245982881972224 rfl
  have hInt114 : (17747077299368216447120361988911616488543057051475486383455120654250205098880250724274389637241337888743692799884727240063105921855618710905327821689252345006249 : Int) * 1099511627776 < ((1555454057627 : Int)+1) * 12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8901135963095182757286724961099982565028974044213567696497494721087083744022253607221515401589308262561705315257345308756807651266750887357876097754017118027775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogK : Rat) * L2.lo))) = N3.frac (1555454057627) 1099511627776 := root129_rdn_cert (1555454057627 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555454057629 : Int)-1) * 12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 < (17747077299379306742999431733503735529794663990228542229533119715116390360603849547947032955639993750590461734974697536724196514681258949998208970177939650262871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3292773311418256967826655266618855039079794971240085177481162912207646265084603965934840947995777044361620578067990212363718983112830341143065226421439505104895 rfl
  have hInt118 : (17747077299379306742999431733503735529794663990228542229533119715116390360603849547947032955639993750590461734974697536724196514681258949998208970177939650262871 : Int) * 1099511627776 ≤ (1555454057629 : Int) * 12544965731395760780620576086067023740338238088483549797646390606554369798951009684980187928463999029278174801102733825783639983021631143936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9252192419977503812793920819448168701258443117243464620165227694346723533866405719045346980468221984916554223034743613419920999908800802792934773578560494895104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) / q11EdgeS001G021082P01LogDown)) + ((q11EdgeS001G021082P01LogK : Rat) * L2.hi))) = N3.frac (1555454057629) 1099511627776 := root129_rup_cert (1555454057629 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G021082P01LogPositive.lo = N3.frac (1555454057627) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G021082P01LogPositive.hi = N3.frac (1555454057629) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555454057627 : Int) * 1099511627776 = (1555454057627 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogK : Rat) * L2.lo))) = q11EdgeS001G021082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555454057629 : Int) * 1099511627776 = (1555454057629 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P01LogY * q11EdgeS001G021082P01LogP6) / ((1 : Rat) - (q11EdgeS001G021082P01LogY ^ 2))))) + ((q11EdgeS001G021082P01LogUp - q11EdgeS001G021082P01LogDown) / q11EdgeS001G021082P01LogDown)) + ((q11EdgeS001G021082P01LogK : Rat) * L2.hi))) = q11EdgeS001G021082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G021082P01LogValue : QI := ⟨((1555454057627 : Rat) / 1099511627776), ((1555454057629 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P01LogValue_exact : logI q11EdgeS001G021082P01LogArgument = q11EdgeS001G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P01LogArgument q11EdgeS001G021082P01LogK q11EdgeS001G021082P01LogPositive q11EdgeS001G021082P01LogValue q11EdgeS001G021082P01LogK_exact q11EdgeS001G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01LogArgument = N3.frac (66136289045525131478019805973335175089) (16071385203702973505024618965506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16071385203702973505024618965506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16071385203702973505024618965506249999 rfl
  have hInt7 : (0 : Int) * 16071385203702973505024618965506250000 < (66136289045525131478019805973335175089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66136289045525131478019805973335175088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P01LogPositive.lo = N3.frac (1555454057627) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082P01LogPositive.hi = N3.frac (1555454057629) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082P01LogValue.lo = N3.frac (1555454057627) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082P01LogValue.hi = N3.frac (1555454057629) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555454057627 : Int) * 1099511627776 = (1555454057627 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082P01LogPositive.lo = q11EdgeS001G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555454057629 : Int) * 1099511627776 = (1555454057629 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082P01LogPositive.hi = q11EdgeS001G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P01AtanMagnitude : Rat := ((8120918776973107783 : Rat) / 432397113000000000)
def q11EdgeS001G021082P01AtanReduced : Rat := ((432397113000000000 : Rat) / 8120918776973107783)
def q11EdgeS001G021082P01AtanRatio : Rat := ((432397113000000000 : Rat) / 8120918776973107783)
def q11EdgeS001G021082P01AtanDown : Rat := ((14635833291 : Rat) / 274877906944)
def q11EdgeS001G021082P01AtanUp : Rat := ((58543333165 : Rat) / 1099511627776)
def q11EdgeS001G021082P01AtanIndex : Nat := 0
theorem q11EdgeS001G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P01AtanArgument = q11EdgeS001G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P01AtanArgument = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt5 : (0 : Int) * 432397113000000000 ≤ (8120918776973107783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8120918776973107783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P01AtanMagnitude = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hInt8 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8120918776973107783 : Int) * 432397113000000000 = (8120918776973107783 : Int) * 432397113000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P01AtanArgument = q11EdgeS001G021082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P01AtanMagnitude = q11EdgeS001G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P01AtanMagnitude = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt5 : (1 : Int) * 432397113000000000 < (8120918776973107783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7688521663973107782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (432397113000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 432397113000000000 * (8120918776973107783 : Int) = (432397113000000000 : Int) * 1 * (8120918776973107783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P01AtanMagnitude) = N3.frac (432397113000000000) (8120918776973107783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P01AtanReduced = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hInt14 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (432397113000000000 : Int) * 8120918776973107783 = (432397113000000000 : Int) * 8120918776973107783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P01AtanMagnitude) = q11EdgeS001G021082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P01AtanIndex_exact : atIdx q11EdgeS001G021082P01AtanReduced = q11EdgeS001G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P01AtanReduced = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8120918776973107783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8120918776973107782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (432397113000000000 : Int) * 8 < (1 : Int) * 8120918776973107783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4661741872973107782 rfl
  have hBridge13 : q11EdgeS001G021082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P01AtanIndex]
theorem q11EdgeS001G021082P01AtanRatio_exact : (q11EdgeS001G021082P01AtanReduced - (q11EdgeS001G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P01AtanReduced * ((q11EdgeS001G021082P01AtanIndex : Rat) / 4)) = q11EdgeS001G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P01AtanReduced = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((432397113000000000 : Int) * 1 - (0 : Int) * 8120918776973107783) * (8120918776973107783 : Int) = (432397113000000000 : Int) * 8120918776973107783 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P01AtanReduced - ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (432397113000000000) (8120918776973107783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432397113000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8120918776973107783 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P01AtanReduced * ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P01AtanReduced * ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (432397113000000000 : Int) * 1 * (8120918776973107783 : Int) = (432397113000000000 : Int) * 8120918776973107783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P01AtanReduced - ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P01AtanReduced * ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (432397113000000000) (8120918776973107783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P01AtanRatio = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hInt35 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8120918776973107783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (432397113000000000 : Int) * 8120918776973107783 = (432397113000000000 : Int) * 8120918776973107783 := rfl
  have hBridge38 : ((q11EdgeS001G021082P01AtanReduced - ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P01AtanReduced * ((q11EdgeS001G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P01AtanDown_exact : rdn q11EdgeS001G021082P01AtanRatio = q11EdgeS001G021082P01AtanDown := by
  have hBridge1 : q11EdgeS001G021082P01AtanRatio = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hInt2 : 0 < (8120918776973107783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58543333164 : Int) * 8120918776973107783 ≤ (432397113000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2152950279349584588 rfl
  have hInt4 : (432397113000000000 : Int) * 1099511627776 < ((58543333164 : Int)+1) * 8120918776973107783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5967968497623523194 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P01AtanRatio) = N3.frac (58543333164) 1099511627776 := root129_rdn_cert (58543333164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58543333164 : Int) * 274877906944 = (14635833291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P01AtanRatio) = q11EdgeS001G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P01AtanUp_exact : rup q11EdgeS001G021082P01AtanRatio = q11EdgeS001G021082P01AtanUp := by
  have hBridge1 : q11EdgeS001G021082P01AtanRatio = N3.frac (432397113000000000) (8120918776973107783) := rfl
  have hInt2 : 0 < (8120918776973107783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58543333165 : Int)-1) * 8120918776973107783 < (432397113000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2152950279349584587 rfl
  have hInt4 : (432397113000000000 : Int) * 1099511627776 ≤ (58543333165 : Int) * 8120918776973107783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5967968497623523195 rfl
  have hBridge5 : (rup q11EdgeS001G021082P01AtanRatio) = N3.frac (58543333165) 1099511627776 := root129_rup_cert (58543333165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P01AtanUp = N3.frac (58543333165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58543333165 : Int) * 1099511627776 = (58543333165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P01AtanRatio) = q11EdgeS001G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P01AtanH0 : Rat := ((947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G021082P01AtanH1 : Rat := ((12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G021082P01AtanH2 : Rat := ((33147542247295129873864107508591381914414852634672119120982982635326437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G021082P01AtanH3 : Rat := ((62660747408955689517143821443347052906745211735 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G021082P01AtanH4 : Rat := ((829208632439960062594367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P01AtanP1 : Rat := ((214207616121943890681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G021082P01AtanP2 : Rat := ((45884902804646076231953565466419678643761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G021082P01AtanP3 : Rat := ((9828895645770333284919107700186625404071415152777941726691241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G021082P01AtanP4 : Rat := ((2105424305391817352630745235433331078210797705195220776368774542079281072344225121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G021082P01AtanP5 : Rat := ((450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G021082P01AtanP6 : Rat := ((96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G021082P01AtanH6_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 6 0 = q11EdgeS001G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P01AtanH5_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 5 1 = q11EdgeS001G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-214207616121943890681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH6)) = q11EdgeS001G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 5 0 q11EdgeS001G021082P01AtanH6 q11EdgeS001G021082P01AtanH5 q11EdgeS001G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a24bae9736a4bc0 : q11EdgeS001G021082P01AtanH4 = N3.frac (829208632439960062594367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanH4_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 4 2 = q11EdgeS001G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH4 = N3.frac (829208632439960062594367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4a24bae9736a4bc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-214207616121943890681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-214207616121943890681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH5) = N3.frac (-214207616121943890681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-214207616121943890681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829208632439960062594367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH5)) = N3.frac (829208632439960062594367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829208632439960062594367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829208632439960062594367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH5)) = q11EdgeS001G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 4 1 q11EdgeS001G021082P01AtanH5 q11EdgeS001G021082P01AtanH4 q11EdgeS001G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccebb2d60cf635b2 : q11EdgeS001G021082P01AtanH3 = N3.frac (62660747408955689517143821443347052906745211735) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanH3_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 3 3 = q11EdgeS001G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH3 = N3.frac (62660747408955689517143821443347052906745211735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ccebb2d60cf635b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH4 = N3.frac (829208632439960062594367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4a24bae9736a4bc0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-214207616121943890681 : Int) * (829208632439960062594367 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-19735867158077892774394458918676156299377103 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH4) = N3.frac (-19735867158077892774394458918676156299377103) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-19735867158077892774394458918676156299377103 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62660747408955689517143821443347052906745211735 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH4)) = N3.frac (62660747408955689517143821443347052906745211735) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62660747408955689517143821443347052906745211735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62660747408955689517143821443347052906745211735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH4)) = q11EdgeS001G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 3 2 q11EdgeS001G021082P01AtanH4 q11EdgeS001G021082P01AtanH3 q11EdgeS001G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7817b43add235115 : q11EdgeS001G021082P01AtanH2 = N3.frac (33147542247295129873864107508591381914414852634672119120982982635326437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanH2_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 2 4 = q11EdgeS001G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH2 = N3.frac (33147542247295129873864107508591381914414852634672119120982982635326437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7817b43add235115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH3 = N3.frac (62660747408955689517143821443347052906745211735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ccebb2d60cf635b2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-214207616121943890681 : Int) * (62660747408955689517143821443347052906745211735 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-13422409326891670633131015723360615101221858779573235147333038341535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH3) = N3.frac (-13422409326891670633131015723360615101221858779573235147333038341535) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-13422409326891670633131015723360615101221858779573235147333038341535 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33147542247295129873864107508591381914414852634672119120982982635326437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH3)) = N3.frac (33147542247295129873864107508591381914414852634672119120982982635326437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33147542247295129873864107508591381914414852634672119120982982635326437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33147542247295129873864107508591381914414852634672119120982982635326437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH3)) = q11EdgeS001G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 2 3 q11EdgeS001G021082P01AtanH3 q11EdgeS001G021082P01AtanH2 q11EdgeS001G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f704c78e8cd06854 : q11EdgeS001G021082P01AtanH1 = N3.frac (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanH1_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 1 5 = q11EdgeS001G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH1 = N3.frac (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f704c78e8cd06854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH2 = N3.frac (33147542247295129873864107508591381914414852634672119120982982635326437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7817b43add235115
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-214207616121943890681 : Int) * (33147542247295129873864107508591381914414852634672119120982982635326437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-7100456005094512486838797562665241483109620362334558866338962011250432099287760322277233597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH2) = N3.frac (-7100456005094512486838797562665241483109620362334558866338962011250432099287760322277233597) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-7100456005094512486838797562665241483109620362334558866338962011250432099287760322277233597 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH2)) = N3.frac (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH2)) = q11EdgeS001G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 1 4 q11EdgeS001G021082P01AtanH2 q11EdgeS001G021082P01AtanH1 q11EdgeS001G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0125279b01545c25 : q11EdgeS001G021082P01AtanH0 = N3.frac (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanH0_exact : hsum (-q11EdgeS001G021082P01AtanDown ^ 2) 0 6 = q11EdgeS001G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge8 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (-214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P01AtanH0 = N3.frac (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0125279b01545c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P01AtanH1 = N3.frac (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f704c78e8cd06854
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-214207616121943890681 : Int) * (12526840246205150753953109047913773747627716443895163627319608281989237510244290829122896135369 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-894448195560010009162163364526940635460529337321887563886021221111080014037947638761617790214646689249851571198763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH1) = N3.frac (-894448195560010009162163364526940635460529337321887563886021221111080014037947638761617790214646689249851571198763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-894448195560010009162163364526940635460529337321887563886021221111080014037947638761617790214646689249851571198763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH1)) = N3.frac (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P01AtanDown ^ 2)) * q11EdgeS001G021082P01AtanH1)) = q11EdgeS001G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P01AtanDown ^ 2) 0 5 q11EdgeS001G021082P01AtanH1 q11EdgeS001G021082P01AtanH0 q11EdgeS001G021082P01AtanH1_exact hBridge33
theorem q11EdgeS001G021082P01AtanP0_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b90d70db5de49a70 : q11EdgeS001G021082P01AtanP1 = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP1_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP1 = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b90d70db5de49a70
  have hBridge2 : q11EdgeS001G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP0 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214207616121943890681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (214207616121943890681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP0 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 0 q11EdgeS001G021082P01AtanP0 q11EdgeS001G021082P01AtanP1 q11EdgeS001G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f8b57c9da8ec45a : q11EdgeS001G021082P01AtanP2 = N3.frac (45884902804646076231953565466419678643761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP2_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP2 = N3.frac (45884902804646076231953565466419678643761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f8b57c9da8ec45a
  have hBridge2 : q11EdgeS001G021082P01AtanP1 = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b90d70db5de49a70
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214207616121943890681 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (45884902804646076231953565466419678643761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP1 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (45884902804646076231953565466419678643761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45884902804646076231953565466419678643761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (45884902804646076231953565466419678643761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP1 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 1 q11EdgeS001G021082P01AtanP1 q11EdgeS001G021082P01AtanP2 q11EdgeS001G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee342ccd1eeb10d5 : q11EdgeS001G021082P01AtanP3 = N3.frac (9828895645770333284919107700186625404071415152777941726691241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP3_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP3 = N3.frac (9828895645770333284919107700186625404071415152777941726691241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee342ccd1eeb10d5
  have hBridge2 : q11EdgeS001G021082P01AtanP2 = N3.frac (45884902804646076231953565466419678643761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f8b57c9da8ec45a
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45884902804646076231953565466419678643761 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (9828895645770333284919107700186625404071415152777941726691241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP2 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (9828895645770333284919107700186625404071415152777941726691241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9828895645770333284919107700186625404071415152777941726691241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (9828895645770333284919107700186625404071415152777941726691241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP2 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 2 q11EdgeS001G021082P01AtanP2 q11EdgeS001G021082P01AtanP3 q11EdgeS001G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b07fdb3b7d8aba2 : q11EdgeS001G021082P01AtanP4 = N3.frac (2105424305391817352630745235433331078210797705195220776368774542079281072344225121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP4_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP4 = N3.frac (2105424305391817352630745235433331078210797705195220776368774542079281072344225121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b07fdb3b7d8aba2
  have hBridge2 : q11EdgeS001G021082P01AtanP3 = N3.frac (9828895645770333284919107700186625404071415152777941726691241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ee342ccd1eeb10d5
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9828895645770333284919107700186625404071415152777941726691241 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2105424305391817352630745235433331078210797705195220776368774542079281072344225121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP3 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (2105424305391817352630745235433331078210797705195220776368774542079281072344225121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2105424305391817352630745235433331078210797705195220776368774542079281072344225121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2105424305391817352630745235433331078210797705195220776368774542079281072344225121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP3 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 3 q11EdgeS001G021082P01AtanP3 q11EdgeS001G021082P01AtanP4 q11EdgeS001G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e68e84340bf9439 : q11EdgeS001G021082P01AtanP5 = N3.frac (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP5_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP5 = N3.frac (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e68e84340bf9439
  have hBridge2 : q11EdgeS001G021082P01AtanP4 = N3.frac (2105424305391817352630745235433331078210797705195220776368774542079281072344225121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b07fdb3b7d8aba2
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2105424305391817352630745235433331078210797705195220776368774542079281072344225121 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP4 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP4 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 4 q11EdgeS001G021082P01AtanP4 q11EdgeS001G021082P01AtanP5 q11EdgeS001G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eda0f97504ec140b : q11EdgeS001G021082P01AtanP6 = N3.frac (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanP6_exact : (q11EdgeS001G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P01AtanP6 = N3.frac (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eda0f97504ec140b
  have hBridge2 : q11EdgeS001G021082P01AtanP5 = N3.frac (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e68e84340bf9439
  have hBridge3 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14635833291 : Int) * (14635833291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (214207616121943890681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P01AtanDown ^ 2) = (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanDown) := pow_two q11EdgeS001G021082P01AtanDown
  have hBridge10 : (q11EdgeS001G021082P01AtanDown ^ 2) = N3.frac (214207616121943890681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450997921383180772348283399306655001951488254553156433535755999617468272402031680057738176556877997401 : Int) * (214207616121943890681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P01AtanP5 * (q11EdgeS001G021082P01AtanDown ^ 2)) = N3.frac (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P01AtanP5 * (q11EdgeS001G021082P01AtanDown ^ 2)) = q11EdgeS001G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P01AtanDown ^ 2) 5 q11EdgeS001G021082P01AtanP5 q11EdgeS001G021082P01AtanP6 q11EdgeS001G021082P01AtanP5_exact hBridge19
def q11EdgeS001G021082P01AtanSeries : QI := ⟨((13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Rat) / (5005 * 2 ^ 494)), ((13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G021082P01AtanShifted : QI := ⟨((13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Rat) / (5005 * 2 ^ 494)), ((13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G021082P01AtanPositive : QI := ⟨((7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G021082P01AtanValue : QI := ⟨((208577590353 : Rat) / 137438953472), ((834310361413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bfd21815cb3c558c : q11EdgeS001G021082P01AtanSeries.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_439cd3a0c79f21d4 : q11EdgeS001G021082P01AtanSeries.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanSeries_exact : atser q11EdgeS001G021082P01AtanRatio = q11EdgeS001G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P01AtanRatio q11EdgeS001G021082P01AtanDown q11EdgeS001G021082P01AtanUp q11EdgeS001G021082P01AtanH0 q11EdgeS001G021082P01AtanP6 q11EdgeS001G021082P01AtanSeries
    q11EdgeS001G021082P01AtanDown_exact q11EdgeS001G021082P01AtanUp_exact q11EdgeS001G021082P01AtanH0_exact q11EdgeS001G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01AtanDown = N3.frac (14635833291) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G021082P01AtanUp = N3.frac (58543333165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P01AtanH0 = N3.frac (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0125279b01545c25
  have hBridge7 : q11EdgeS001G021082P01AtanP6 = N3.frac (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eda0f97504ec140b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14635833291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14635833291 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14635833291 : Int) * (947216325905182146036302239045178766549270696858252922883619788818551600112613682698394163967953635917659634445558997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (13863300236461770562376936004755267444508133256848787236838138223776947067329510686259268017242288481708176212625202695397169127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) = N3.frac (13863300236461770562376936004755267444508133256848787236838138223776947067329510686259268017242288481708176212625202695397169127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14635833291 : Int) * (96607189615443016964273337073154839405561455413586910281242352070330862508920228569422117627695516196294613509721746120081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) = N3.frac (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat)) = N3.frac (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13863300236461770562376936004755267444508133256848787236838138223776947067329510686259268017242288481708176212625202695397169127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) - ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat))) = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13863300236461770562376936004755267444508133256848787236838138223776947067329510686259268017242288481708176212625202695397169127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1413926721923650395399189464358944100969674999688587475216036989270091210892798465759677533807143979557158395249563884010931583416571 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13617257550754186137522837159721962910797151593672047242054949429098426511811309312075546511721366009975232999026335064667593393880684755657680318165371 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) + ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat))) = N3.frac (13617257550754186137522837159721962910797151593672047242054949429098426511811309312075546511721366009975232999026335064667593393880684755657680318165371) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58543333165 : Int) * 274877906944 - (14635833291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G021082P01AtanUp - q11EdgeS001G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((13617257550754186137522837159721962910797151593672047242054949429098426511811309312075546511721366009975232999026335064667593393880684755657680318165371 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) + ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P01AtanUp - q11EdgeS001G021082P01AtanDown)) = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P01AtanSeries.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfd21815cb3c558c
  have hBridge52 : q11EdgeS001G021082P01AtanSeries.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_439cd3a0c79f21d4
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) - ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat))) = q11EdgeS001G021082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanH0) + ((q11EdgeS001G021082P01AtanDown * q11EdgeS001G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P01AtanUp - q11EdgeS001G021082P01AtanDown)) = q11EdgeS001G021082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f1a766e842b064a : q11EdgeS001G021082P01AtanShifted.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6f48cf6a42cff26 : q11EdgeS001G021082P01AtanShifted.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanShifted_exact : atanS q11EdgeS001G021082P01AtanReduced = q11EdgeS001G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P01AtanReduced q11EdgeS001G021082P01AtanRatio q11EdgeS001G021082P01AtanIndex q11EdgeS001G021082P01AtanSeries q11EdgeS001G021082P01AtanShifted
    q11EdgeS001G021082P01AtanIndex_exact q11EdgeS001G021082P01AtanRatio_exact q11EdgeS001G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01AtanSeries.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfd21815cb3c558c
  have hBridge5 : q11EdgeS001G021082P01AtanSeries.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_439cd3a0c79f21d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P01AtanSeries.lo) = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P01AtanSeries.hi) = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P01AtanShifted.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f1a766e842b064a
  have hBridge17 : q11EdgeS001G021082P01AtanShifted.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6f48cf6a42cff26
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P01AtanSeries.lo) = q11EdgeS001G021082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P01AtanSeries.hi) = q11EdgeS001G021082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_556c5648c2c01939 : q11EdgeS001G021082P01AtanPositive.lo = N3.frac (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9249a27a128981ff : q11EdgeS001G021082P01AtanPositive.hi = N3.frac (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P01AtanPositive_exact : atanP q11EdgeS001G021082P01AtanMagnitude = q11EdgeS001G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P01AtanMagnitude q11EdgeS001G021082P01AtanReduced q11EdgeS001G021082P01AtanShifted q11EdgeS001G021082P01AtanPositive
    q11EdgeS001G021082P01AtanReduced_exact q11EdgeS001G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01AtanMagnitude = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt7 : (1 : Int) * 432397113000000000 < (8120918776973107783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7688521663973107782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P01AtanShifted.lo = N3.frac (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f1a766e842b064a
  have hBridge24 : q11EdgeS001G021082P01AtanShifted.hi = N3.frac (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6f48cf6a42cff26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13617257550987007117689205958902722312939837206116205642710311150167793452412851688844030134521211527339865744346758515588512575996354559251358164775291 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P01AtanShifted.hi) = N3.frac (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13617257550754185048799261278511158453421264037285089495405199668886070595462827574105314124266547375023531967525470805655629051716494067240361087405701 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P01AtanShifted.lo) = N3.frac (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P01AtanPositive.lo = N3.frac (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_556c5648c2c01939
  have hBridge46 : q11EdgeS001G021082P01AtanPositive.hi = N3.frac (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9249a27a128981ff
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P01AtanShifted.hi) = q11EdgeS001G021082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P01AtanShifted.lo) = q11EdgeS001G021082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P01AtanValue_exact : atanI q11EdgeS001G021082P01AtanArgument = q11EdgeS001G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P01AtanArgument q11EdgeS001G021082P01AtanMagnitude q11EdgeS001G021082P01AtanPositive q11EdgeS001G021082P01AtanValue
    q11EdgeS001G021082P01AtanMagnitude_exact q11EdgeS001G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01AtanArgument = N3.frac (8120918776973107783) (432397113000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (432397113000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432397112999999999 rfl
  have hInt7 : (0 : Int) * 432397113000000000 ≤ (8120918776973107783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8120918776973107783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P01AtanPositive.lo = N3.frac (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_556c5648c2c01939
  have hBridge10 : q11EdgeS001G021082P01AtanPositive.hi = N3.frac (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9249a27a128981ff
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668620722824 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3223369390108898742407141379812421430479866474397290912652285118797843208954302222283144301301809659911182145066847843601765455266614711224884171565709442032894738432 rfl
  have hInt13 : (7409857029227298272978620517463353492056031422767252760750607783404639115375188123958372345219541115069356414716601306833270818353474826545922471976133910332615150257 : Int) * 1099511627776 < ((1668620722824 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1659240451869707856988138037410952744605050308114640527988365063366214776293487442936271963020933251230984664390227202520646144194272122511985306834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P01AtanPositive.lo) = N3.frac (1668620722824) 1099511627776 := root129_rdn_cert (1668620722824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668620722826 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3223392249139576282482230667107192883408182544631141376766883007820924956762761728646863448121459220982327632456882064674278835033408578875435802998469607343075098623 rfl
  have hInt17 : (7409857029231739001550891703429982591099123183333577382848740334718354680341872974958050591273989447404172630880539997545843597062470187357188618515796552203936216399 : Int) * 1099511627776 ≤ (1668620722826 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1659217592839030316913048750116181291676734237880790063873767174343133028485027936572552816201283690159839177000192981448132764427478254861433675401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G021082P01AtanPositive.hi) = N3.frac (1668620722826) 1099511627776 := root129_rup_cert (1668620722826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P01AtanValue.lo = N3.frac (208577590353) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G021082P01AtanValue.hi = N3.frac (834310361413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668620722824 : Int) * 137438953472 = (208577590353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P01AtanPositive.lo) = q11EdgeS001G021082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668620722826 : Int) * 549755813888 = (834310361413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P01AtanPositive.hi) = q11EdgeS001G021082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P01 : EV := ⟨⟨((-471868485275 : Rat) / 1099511627776), ((-58983560659 : Rat) / 137438953472)⟩, ⟨((1555454057627 : Rat) / 2199023255552), ((1555454057629 : Rat) / 2199023255552)⟩, ⟨((208577590353 : Rat) / 137438953472), ((834310361413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G021082P01AtU_exact : edge q11EdgeS001G021082P01U q11EdgeS001G021082Y = q11EdgeS001G021082P01 := by
  refine q11Edge082_exact q11EdgeS001G021082P01U q11EdgeS001G021082Y q11EdgeS001G021082P01LogArgument q11EdgeS001G021082P01AtanArgument q11EdgeS001G021082P01LogValue q11EdgeS001G021082P01AtanValue q11EdgeS001G021082P01
    q11EdgeS001G021082P01LogArgument_exact q11EdgeS001G021082P01AtanArgument_exact q11EdgeS001G021082P01LogValue_exact q11EdgeS001G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P01U = N3.frac (8120918776973107783) (4008913219777022500) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (4008913219777022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4008913219777022499 rfl
  have hInt18 : (0 : Int) * 4008913219777022500 ≤ (8120918776973107783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8120918776973107783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P01LogValue.lo = N3.frac (1555454057627) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082P01LogValue.hi = N3.frac (1555454057629) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555454057627 : Int) * (2199023255552 : Int) = (1555454057627 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) = N3.frac (1555454057627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555454057629 : Int) * (2199023255552 : Int) = (1555454057629 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) = N3.frac (1555454057629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P01AtanValue.lo = N3.frac (208577590353) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G021082P01AtanValue.hi = N3.frac (834310361413) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555454057627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643569197925 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643569197925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352627735991180739579006156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8120918776973107783 : Int) * (-643569197925 : Int) * (352627735991180739579006156800 : Int) = (-209054927348426197407995398011 : Int) * 4008913219777022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (-209054927348426197407995398011) (352627735991180739579006156800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (208577590353 : Int) * (1721815117144437204975616 : Int) = (281838587203543284028125 : Int) * 1603565287910809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.lo) = N3.frac (281838587203543284028125) (1721815117144437204975616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352627735991180739579006156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352627735991180739579006156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-209054927348426197407995398011 : Int) * 1721815117144437204975616 + (281838587203543284028125 : Int) * 352627735991180739579006156800) * (352627735991180739579006156800 : Int) = (-151334384689140532839035398011 : Int) * 352627735991180739579006156800 * 1721815117144437204975616 := rfl
  have hBridge57 : ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.lo)) = N3.frac (-151334384689140532839035398011) (352627735991180739579006156800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555454057629 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643569197923 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643569197923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4008913219777022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8120918776973107783 : Int) * (-643569197923 : Int) * (8815693399779518489475153920000 : Int) = (-5226373183694413097645938734709 : Int) * 4008913219777022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (-5226373183694413097645938734709) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (834310361413 : Int) * (6887260468577748819902464 : Int) = (1127354348815524377090625 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.hi) = N3.frac (1127354348815524377090625) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5226373183694413097645938734709 : Int) * 6887260468577748819902464 + (1127354348815524377090625 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-3783359617210541894969938734709 : Int) * 8815693399779518489475153920000 * 6887260468577748819902464 := rfl
  have hBridge77 : ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.hi)) = N3.frac (-3783359617210541894969938734709) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352627735991180739579006156800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-471868485275 : Int) * 352627735991180739579006156800 ≤ (-151334384689140532839035398011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74777331632083338356498366464 rfl
  have hInt80 : (-151334384689140532839035398011 : Int) * 1099511627776 < ((-471868485275 : Int)+1) * 352627735991180739579006156800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277850404359097401222507790335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.lo))) = N3.frac (-471868485275) 1099511627776 := root129_rdn_cert (-471868485275 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-471868485272 : Int)-1) * 8815693399779518489475153920000 < (-3783359617210541894969938734709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3997838352496908212041800482815 rfl
  have hInt84 : (-3783359617210541894969938734709 : Int) * 1099511627776 ≤ (-471868485272 : Int) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4817855047282610277433353437184 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.hi))) = N3.frac (-471868485272) 1099511627776 := root129_rup_cert (-471868485272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P01.g.lo = N3.frac (-471868485275) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-471868485275 : Int) * 1099511627776 = (-471868485275 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.lo))) = q11EdgeS001G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P01.g.hi = N3.frac (-58983560659) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-471868485272 : Int) * 137438953472 = (-58983560659 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P01AtanValue.hi))) = q11EdgeS001G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P01.l.lo = N3.frac (1555454057627) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555454057627 : Int) * 2199023255552 = (1555454057627 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.lo) = q11EdgeS001G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P01.l.hi = N3.frac (1555454057629) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555454057629 : Int) * 2199023255552 = (1555454057629 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P01LogValue.hi) = q11EdgeS001G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P01.a.lo = N3.frac (208577590353) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208577590353 : Int) * 137438953472 = (208577590353 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G021082P01AtanValue.lo = q11EdgeS001G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P01.a.hi = N3.frac (834310361413) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834310361413 : Int) * 549755813888 = (834310361413 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G021082P01AtanValue.hi = q11EdgeS001G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P01_exact : edge (q11EdgeS001G021082X - pinnedEdge 1) q11EdgeS001G021082Y = q11EdgeS001G021082P01 := by
  rw [q11EdgeS001G021082P01U_exact]
  exact q11EdgeS001G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
