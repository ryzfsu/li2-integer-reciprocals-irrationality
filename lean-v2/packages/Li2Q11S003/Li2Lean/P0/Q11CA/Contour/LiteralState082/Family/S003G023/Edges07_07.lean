/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082P07U : Rat := ((783706803403527479843 : Rat) / 638463140367371800625)
def q11EdgeS003G023082P07LogArgument : Rat := ((658322637701309308749619933346442771304649 : Rat) / 407635181607766306883944964894454750390625)
def q11EdgeS003G023082P07AtanArgument : Rat := ((783706803403527479843 : Rat) / 210062571631250000000)
theorem q11EdgeS003G023082P07U_exact : q11EdgeS003G023082X - pinnedEdge 7 = q11EdgeS003G023082P07U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (36 : Int) * 5107705122938974405000) * (638463140367371800625 : Int) = (783706803403527479843 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 7) = N3.frac (783706803403527479843) (638463140367371800625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P07U = N3.frac (783706803403527479843) (638463140367371800625) := rfl
  have hInt9 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (783706803403527479843 : Int) * 638463140367371800625 = (783706803403527479843 : Int) * 638463140367371800625 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 7) = q11EdgeS003G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P07LogArgument_exact : q11EdgeS003G023082P07U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P07LogArgument := by
  have hBridge1 : q11EdgeS003G023082P07U = N3.frac (783706803403527479843) (638463140367371800625) := rfl
  have hInt2 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (783706803403527479843 : Int) * (783706803403527479843 : Int) * (407635181607766306883944964894454750390625 : Int) = (614196353700975271463643370846442771304649 : Int) * 638463140367371800625 * 638463140367371800625 := rfl
  have hBridge6 : (q11EdgeS003G023082P07U * q11EdgeS003G023082P07U) = N3.frac (614196353700975271463643370846442771304649) (407635181607766306883944964894454750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07U ^ 2) = (q11EdgeS003G023082P07U * q11EdgeS003G023082P07U) := pow_two q11EdgeS003G023082P07U
  have hBridge8 : (q11EdgeS003G023082P07U ^ 2) = N3.frac (614196353700975271463643370846442771304649) (407635181607766306883944964894454750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((614196353700975271463643370846442771304649 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 407635181607766306883944964894454750390625) * (407635181607766306883944964894454750390625 : Int) = (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P07U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P07LogArgument = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := rfl
  have hInt23 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 = (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 := rfl
  have hBridge26 : ((q11EdgeS003G023082P07U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P07AtanArgument_exact : q11EdgeS003G023082P07U / q11EdgeS003G023082Y = q11EdgeS003G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P07U = N3.frac (783706803403527479843) (638463140367371800625) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (783706803403527479843 : Int) * 1021541024587794881 * (210062571631250000000 : Int) = (783706803403527479843 : Int) * 638463140367371800625 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P07U / q11EdgeS003G023082Y) = N3.frac (783706803403527479843) (210062571631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P07AtanArgument = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hInt10 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783706803403527479843 : Int) * 210062571631250000000 = (783706803403527479843 : Int) * 210062571631250000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P07U / q11EdgeS003G023082Y) = q11EdgeS003G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P07LogK : Int := 1
def q11EdgeS003G023082P07LogDown : Rat := ((110980575837 : Rat) / 137438953472)
def q11EdgeS003G023082P07LogUp : Rat := ((887844606697 : Rat) / 1099511627776)
def q11EdgeS003G023082P07LogY : Rat := ((-26458377635 : Rat) / 248419529309)
theorem q11EdgeS003G023082P07LogK_exact : logRed q11EdgeS003G023082P07LogArgument = q11EdgeS003G023082P07LogK := by
  have hBridge1 : q11EdgeS003G023082P07LogArgument = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := rfl
  have hInt2 : (407635181607766306883944964894454750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-87703820780644249989727156249127772474026 : Int) * 658322637701309308749619933346442771304649 + (141639910483370820333212927106855493192283 : Int) * 407635181607766306883944964894454750390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P07LogArgument.num = (658322637701309308749619933346442771304649 : Int) ∧ q11EdgeS003G023082P07LogArgument.den = (407635181607766306883944964894454750390625 : Nat) := N3.canonical hInt2 (-87703820780644249989727156249127772474026) (141639910483370820333212927106855493192283) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 658322637701309308749619933346442771304649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (658322637701309308749619933346442771304649 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 658322637701309308749619933346442771304649 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 407635181607766306883944964894454750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (407635181607766306883944964894454750390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 407635181607766306883944964894454750390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (658322637701309308749619933346442771304649 : Int) * 1 * (407635181607766306883944964894454750390625 : Int) = (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P07LogArgument / pow2z (0 : Int)) = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (407635181607766306883944964894454750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407635181607766306883944964894454750390624 rfl
  have hInt41 : (4 : Int) * 407635181607766306883944964894454750390625 < (658322637701309308749619933346442771304649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344427186672862698713079940461509312351446 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 658322637701309308749619933346442771304649 : Int) - (Nat.log2 407635181607766306883944964894454750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G023082P07LogDown_exact : rdn (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK) = q11EdgeS003G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogArgument = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := rfl
  have hInt10 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815270363215532613767889929788909500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658322637701309308749619933346442771304649 : Int) * 1 * (815270363215532613767889929788909500781250 : Int) = (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK) = N3.frac (658322637701309308749619933346442771304649) (815270363215532613767889929788909500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815270363215532613767889929788909500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (887844606696 : Int) * 815270363215532613767889929788909500781250 ≤ (658322637701309308749619933346442771304649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756885600842862787830504392536514205080624 rfl
  have hInt18 : (658322637701309308749619933346442771304649 : Int) * 1099511627776 < ((887844606696 : Int)+1) * 815270363215532613767889929788909500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58384762372669825937385537252395295700625 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK)) = N3.frac (887844606696) 1099511627776 := root129_rdn_cert (887844606696 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P07LogDown = N3.frac (110980575837) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (887844606696 : Int) * 137438953472 = (110980575837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK)) = q11EdgeS003G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P07LogUp_exact : rup (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK) = q11EdgeS003G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogArgument = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := rfl
  have hInt10 : (407635181607766306883944964894454750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815270363215532613767889929788909500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658322637701309308749619933346442771304649 : Int) * 1 * (815270363215532613767889929788909500781250 : Int) = (658322637701309308749619933346442771304649 : Int) * 407635181607766306883944964894454750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK) = N3.frac (658322637701309308749619933346442771304649) (815270363215532613767889929788909500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815270363215532613767889929788909500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((887844606697 : Int)-1) * 815270363215532613767889929788909500781250 < (658322637701309308749619933346442771304649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756885600842862787830504392536514205080623 rfl
  have hInt18 : (658322637701309308749619933346442771304649 : Int) * 1099511627776 ≤ (887844606697 : Int) * 815270363215532613767889929788909500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58384762372669825937385537252395295700626 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK)) = N3.frac (887844606697) 1099511627776 := root129_rup_cert (887844606697 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P07LogUp = N3.frac (887844606697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (887844606697 : Int) * 1099511627776 = (887844606697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P07LogArgument / pow2z q11EdgeS003G023082P07LogK)) = q11EdgeS003G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P07LogY_exact : logCoordinate q11EdgeS003G023082P07LogDown = q11EdgeS003G023082P07LogY := by
  have hBridge1 : q11EdgeS003G023082P07LogDown = N3.frac (110980575837) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((110980575837 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-26458377635 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P07LogDown - (1 : Rat)) = N3.frac (-26458377635) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((110980575837 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (248419529309 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P07LogDown + (1 : Rat)) = N3.frac (248419529309) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26458377635 : Int) * 137438953472 * (248419529309 : Int) = (-26458377635 : Int) * 137438953472 * (248419529309 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P07LogDown - (1 : Rat)) / (q11EdgeS003G023082P07LogDown + (1 : Rat))) = N3.frac (-26458377635) (248419529309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P07LogDown = ((q11EdgeS003G023082P07LogDown - (1 : Rat)) / (q11EdgeS003G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P07LogDown = N3.frac (-26458377635) (248419529309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt23 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26458377635 : Int) * 248419529309 = (-26458377635 : Int) * 248419529309 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P07LogDown = q11EdgeS003G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P07LogH0 : Rat := ((88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124 : Rat) / 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699)
def q11EdgeS003G023082P07LogH1 : Rat := ((481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273 : Rat) / 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779)
def q11EdgeS003G023082P07LogH2 : Rat := ((23457700627622983351956571596054832372419257870002867575341587251047584 : Rat) / 116337467704621269715993750042074801226046996713857227943996903509342295)
def q11EdgeS003G023082P07LogH3 : Rat := ((54341330546789775230672403538260741154449812777 : Rat) / 377031931458505236119564266699808706756432950739)
def q11EdgeS003G023082P07LogH4 : Rat := ((685135299686842623931316 : Rat) / 6109513991668405891730619)
def q11EdgeS003G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P07LogP1 : Rat := ((700045747076268193225 : Rat) / 61712262542105110017481)
def q11EdgeS003G023082P07LogP2 : Rat := ((490064047999570457602887765447805935900625 : Rat) / 3808403348065709455753174411109178856125585361)
def q11EdgeS003G023082P07LogP3 : Rat := ((343067252597079456177202309497528810321748887663445831898265625 : Rat) / 235025187282063171143421717256716770153630296391630763523226067695641)
def q11EdgeS003G023082P07LogP4 : Rat := ((240162771141725297428167294156723536256383790376399540569502292934084666229875390625 : Rat) / 14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321)
def q11EdgeS003G023082P07LogP5 : Rat := ((168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625 : Rat) / 895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401)
def q11EdgeS003G023082P07LogP6 : Rat := ((117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625 : Rat) / 55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881)
theorem q11EdgeS003G023082P07LogH6_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 6 0 = q11EdgeS003G023082P07LogH6 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P07LogH5_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 5 1 = q11EdgeS003G023082P07LogH5 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61712262542105110017481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH6)) = q11EdgeS003G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 5 0 q11EdgeS003G023082P07LogH6 q11EdgeS003G023082P07LogH5 q11EdgeS003G023082P07LogH6_exact hBridge32
theorem q11EdgeS003G023082P07LogH4_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 4 2 = q11EdgeS003G023082P07LogH4 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH4 = N3.frac (685135299686842623931316) (6109513991668405891730619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (678834887963156210192291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (1 : Int) * (678834887963156210192291 : Int) = (700045747076268193225 : Int) * 61712262542105110017481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH5) = N3.frac (700045747076268193225) (678834887963156210192291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678834887963156210192291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6109513991668405891730619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 678834887963156210192291 + (700045747076268193225 : Int) * 9) * (6109513991668405891730619 : Int) = (685135299686842623931316 : Int) * 9 * 678834887963156210192291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH5)) = N3.frac (685135299686842623931316) (6109513991668405891730619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6109513991668405891730619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6109513991668405891730619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (685135299686842623931316 : Int) * 6109513991668405891730619 = (685135299686842623931316 : Int) * 6109513991668405891730619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH5)) = q11EdgeS003G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 4 1 q11EdgeS003G023082P07LogH5 q11EdgeS003G023082P07LogH4 q11EdgeS003G023082P07LogH5_exact hBridge32
theorem q11EdgeS003G023082P07LogH3_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 3 3 = q11EdgeS003G023082P07LogH3 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH3 = N3.frac (54341330546789775230672403538260741154449812777) (377031931458505236119564266699808706756432950739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH4 = N3.frac (685135299686842623931316) (6109513991668405891730619) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6109513991668405891730619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (685135299686842623931316 : Int) * (377031931458505236119564266699808706756432950739 : Int) = (479626052717598642163222581145211617816534100 : Int) * 61712262542105110017481 * 6109513991668405891730619 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH4) = N3.frac (479626052717598642163222581145211617816534100) (377031931458505236119564266699808706756432950739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377031931458505236119564266699808706756432950739 + (479626052717598642163222581145211617816534100 : Int) * 7) * (377031931458505236119564266699808706756432950739 : Int) = (54341330546789775230672403538260741154449812777 : Int) * 7 * 377031931458505236119564266699808706756432950739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH4)) = N3.frac (54341330546789775230672403538260741154449812777) (377031931458505236119564266699808706756432950739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54341330546789775230672403538260741154449812777 : Int) * 377031931458505236119564266699808706756432950739 = (54341330546789775230672403538260741154449812777 : Int) * 377031931458505236119564266699808706756432950739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH4)) = q11EdgeS003G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 3 2 q11EdgeS003G023082P07LogH4 q11EdgeS003G023082P07LogH3 q11EdgeS003G023082P07LogH4_exact hBridge32
theorem q11EdgeS003G023082P07LogH2_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 2 4 = q11EdgeS003G023082P07LogH2 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH2 = N3.frac (23457700627622983351956571596054832372419257870002867575341587251047584) (116337467704621269715993750042074801226046996713857227943996903509342295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH3 = N3.frac (54341330546789775230672403538260741154449812777) (377031931458505236119564266699808706756432950739) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377031931458505236119564266699808706756432950739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23267493540924253943198750008414960245209399342771445588799380701868459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (54341330546789775230672403538260741154449812777 : Int) * (23267493540924253943198750008414960245209399342771445588799380701868459 : Int) = (38041417339745881751564317527974425441971705446284397308441309835825 : Int) * 61712262542105110017481 * 377031931458505236119564266699808706756432950739 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH3) = N3.frac (38041417339745881751564317527974425441971705446284397308441309835825) (23267493540924253943198750008414960245209399342771445588799380701868459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23267493540924253943198750008414960245209399342771445588799380701868459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116337467704621269715993750042074801226046996713857227943996903509342295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23267493540924253943198750008414960245209399342771445588799380701868459 + (38041417339745881751564317527974425441971705446284397308441309835825 : Int) * 5) * (116337467704621269715993750042074801226046996713857227943996903509342295 : Int) = (23457700627622983351956571596054832372419257870002867575341587251047584 : Int) * 5 * 23267493540924253943198750008414960245209399342771445588799380701868459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH3)) = N3.frac (23457700627622983351956571596054832372419257870002867575341587251047584) (116337467704621269715993750042074801226046996713857227943996903509342295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116337467704621269715993750042074801226046996713857227943996903509342295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116337467704621269715993750042074801226046996713857227943996903509342295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23457700627622983351956571596054832372419257870002867575341587251047584 : Int) * 116337467704621269715993750042074801226046996713857227943996903509342295 = (23457700627622983351956571596054832372419257870002867575341587251047584 : Int) * 116337467704621269715993750042074801226046996713857227943996903509342295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH3)) = q11EdgeS003G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 2 3 q11EdgeS003G023082P07LogH3 q11EdgeS003G023082P07LogH2 q11EdgeS003G023082P07LogH3_exact hBridge32
theorem q11EdgeS003G023082P07LogH1_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 1 5 = q11EdgeS003G023082P07LogH1 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH1 = N3.frac (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273) (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH2 = N3.frac (23457700627622983351956571596054832372419257870002867575341587251047584) (116337467704621269715993750042074801226046996713857227943996903509342295) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116337467704621269715993750042074801226046996713857227943996903509342295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (23457700627622983351956571596054832372419257870002867575341587251047584 : Int) * (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) = (3284292712111155331814151108251433873081295635173288688772512172573104379133268344036283680 : Int) * 61712262542105110017481 * 116337467704621269715993750042074801226046996713857227943996903509342295 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH2) = N3.frac (3284292712111155331814151108251433873081295635173288688772512172573104379133268344036283680) (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 + (3284292712111155331814151108251433873081295635173288688772512172573104379133268344036283680 : Int) * 3) * (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) = (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273 : Int) * 3 * 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH2)) = N3.frac (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273) (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273 : Int) * 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 = (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273 : Int) * 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH2)) = q11EdgeS003G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 1 4 q11EdgeS003G023082P07LogH2 q11EdgeS003G023082P07LogH1 q11EdgeS003G023082P07LogH2_exact hBridge32
theorem q11EdgeS003G023082P07LogH0_exact : hsum (q11EdgeS003G023082P07LogY ^ 2) 0 6 = q11EdgeS003G023082P07LogH0 := by
  have hBridge1 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt2 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge6 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge8 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P07LogH0 = N3.frac (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124) (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P07LogH1 = N3.frac (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273) (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779) := rfl
  have hInt19 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700045747076268193225 : Int) * (481914182743528631108809357350383180448846960760409815384865636505086742712579316935653794273 : Int) * (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) = (337361974085342733987805287102665352359635964368463479468959285731793428207656963609558371327413565404317562400425 : Int) * 61712262542105110017481 * 1435889670094252427330985618726395239727296995375709580088279372997540915000338145774852531779 := rfl
  have hBridge23 : ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH1) = N3.frac (337361974085342733987805287102665352359635964368463479468959285731793428207656963609558371327413565404317562400425) (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 + (337361974085342733987805287102665352359635964368463479468959285731793428207656963609558371327413565404317562400425 : Int) * 1) * (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) = (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124 : Int) * 1 * 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH1)) = N3.frac (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124) (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124 : Int) * 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 = (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124 : Int) * 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P07LogY ^ 2) * q11EdgeS003G023082P07LogH1)) = q11EdgeS003G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 0 5 q11EdgeS003G023082P07LogH1 q11EdgeS003G023082P07LogH0 q11EdgeS003G023082P07LogH1_exact hBridge32
theorem q11EdgeS003G023082P07LogP0_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P07LogP0 := by
  have hBridge1 : q11EdgeS003G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P07LogP1_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P07LogP1 := by
  have hBridge1 : q11EdgeS003G023082P07LogP1 = N3.frac (700045747076268193225) (61712262542105110017481) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (700045747076268193225 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 1 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP0 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700045747076268193225 : Int) * 61712262542105110017481 = (700045747076268193225 : Int) * 61712262542105110017481 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP0 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 0 q11EdgeS003G023082P07LogP0 q11EdgeS003G023082P07LogP1 q11EdgeS003G023082P07LogP0_exact hBridge19
theorem q11EdgeS003G023082P07LogP2_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P07LogP2 := by
  have hBridge1 : q11EdgeS003G023082P07LogP2 = N3.frac (490064047999570457602887765447805935900625) (3808403348065709455753174411109178856125585361) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP1 = N3.frac (700045747076268193225) (61712262542105110017481) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3808403348065709455753174411109178856125585361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700045747076268193225 : Int) * (700045747076268193225 : Int) * (3808403348065709455753174411109178856125585361 : Int) = (490064047999570457602887765447805935900625 : Int) * 61712262542105110017481 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP1 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (490064047999570457602887765447805935900625) (3808403348065709455753174411109178856125585361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3808403348065709455753174411109178856125585361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3808403348065709455753174411109178856125585361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490064047999570457602887765447805935900625 : Int) * 3808403348065709455753174411109178856125585361 = (490064047999570457602887765447805935900625 : Int) * 3808403348065709455753174411109178856125585361 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP1 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 1 q11EdgeS003G023082P07LogP1 q11EdgeS003G023082P07LogP2 q11EdgeS003G023082P07LogP1_exact hBridge19
theorem q11EdgeS003G023082P07LogP3_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P07LogP3 := by
  have hBridge1 : q11EdgeS003G023082P07LogP3 = N3.frac (343067252597079456177202309497528810321748887663445831898265625) (235025187282063171143421717256716770153630296391630763523226067695641) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP2 = N3.frac (490064047999570457602887765447805935900625) (3808403348065709455753174411109178856125585361) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (3808403348065709455753174411109178856125585361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235025187282063171143421717256716770153630296391630763523226067695641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490064047999570457602887765447805935900625 : Int) * (700045747076268193225 : Int) * (235025187282063171143421717256716770153630296391630763523226067695641 : Int) = (343067252597079456177202309497528810321748887663445831898265625 : Int) * 3808403348065709455753174411109178856125585361 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP2 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (343067252597079456177202309497528810321748887663445831898265625) (235025187282063171143421717256716770153630296391630763523226067695641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235025187282063171143421717256716770153630296391630763523226067695641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235025187282063171143421717256716770153630296391630763523226067695641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343067252597079456177202309497528810321748887663445831898265625 : Int) * 235025187282063171143421717256716770153630296391630763523226067695641 = (343067252597079456177202309497528810321748887663445831898265625 : Int) * 235025187282063171143421717256716770153630296391630763523226067695641 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP2 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 2 q11EdgeS003G023082P07LogP2 q11EdgeS003G023082P07LogP3 q11EdgeS003G023082P07LogP2_exact hBridge19
theorem q11EdgeS003G023082P07LogP4_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P07LogP4 := by
  have hBridge1 : q11EdgeS003G023082P07LogP4 = N3.frac (240162771141725297428167294156723536256383790376399540569502292934084666229875390625) (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP3 = N3.frac (343067252597079456177202309497528810321748887663445831898265625) (235025187282063171143421717256716770153630296391630763523226067695641) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (235025187282063171143421717256716770153630296391630763523226067695641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (343067252597079456177202309497528810321748887663445831898265625 : Int) * (700045747076268193225 : Int) * (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 : Int) = (240162771141725297428167294156723536256383790376399540569502292934084666229875390625 : Int) * 235025187282063171143421717256716770153630296391630763523226067695641 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP3 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (240162771141725297428167294156723536256383790376399540569502292934084666229875390625) (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240162771141725297428167294156723536256383790376399540569502292934084666229875390625 : Int) * 14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 = (240162771141725297428167294156723536256383790376399540569502292934084666229875390625 : Int) * 14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP3 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 3 q11EdgeS003G023082P07LogP3 q11EdgeS003G023082P07LogP4 q11EdgeS003G023082P07LogP3_exact hBridge19
theorem q11EdgeS003G023082P07LogP5_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P07LogP5 := by
  have hBridge1 : q11EdgeS003G023082P07LogP5 = N3.frac (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625) (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP4 = N3.frac (240162771141725297428167294156723536256383790376399540569502292934084666229875390625) (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240162771141725297428167294156723536256383790376399540569502292934084666229875390625 : Int) * (700045747076268193225 : Int) * (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 : Int) = (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625 : Int) * 14503936061558105326575612310367628684114111064401106869578579525227686010104425714897500321 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP4 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625) (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625 : Int) * 895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 = (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625 : Int) * 895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP4 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 4 q11EdgeS003G023082P07LogP4 q11EdgeS003G023082P07LogP5 q11EdgeS003G023082P07LogP4_exact hBridge19
theorem q11EdgeS003G023082P07LogP6_exact : (q11EdgeS003G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P07LogP6 := by
  have hBridge1 : q11EdgeS003G023082P07LogP6 = N3.frac (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625) (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881) := rfl
  have hBridge2 : q11EdgeS003G023082P07LogP5 = N3.frac (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625) (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401) := rfl
  have hBridge3 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hInt4 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge8 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge10 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge9.trans hBridge8
  have hInt11 : (895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168124926543815909341787111123034321759452178148845199612619173715210149351716113059524690434859853515625 : Int) * (700045747076268193225 : Int) * (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 : Int) = (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625 : Int) * 895070710124779778474696515454787891715831026941791928371811028420133825063704615310917835758609618162863513111401 * 61712262542105110017481 := rfl
  have hBridge15 : (q11EdgeS003G023082P07LogP5 * (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625) (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625 : Int) * 55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 = (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625 : Int) * 55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 := rfl
  have hBridge19 : (q11EdgeS003G023082P07LogP5 * (q11EdgeS003G023082P07LogY ^ 2)) = q11EdgeS003G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07LogY ^ 2) 5 q11EdgeS003G023082P07LogP5 q11EdgeS003G023082P07LogP6 q11EdgeS003G023082P07LogP5_exact hBridge19
def q11EdgeS003G023082P07LogPositive : QI := ⟨((263510347775 : Rat) / 549755813888), ((527020695553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P07LogPositive_exact : logPos q11EdgeS003G023082P07LogArgument q11EdgeS003G023082P07LogK = q11EdgeS003G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P07LogArgument q11EdgeS003G023082P07LogK q11EdgeS003G023082P07LogDown q11EdgeS003G023082P07LogUp q11EdgeS003G023082P07LogY q11EdgeS003G023082P07LogH0 q11EdgeS003G023082P07LogP6 q11EdgeS003G023082P07LogPositive
    q11EdgeS003G023082P07LogDown_exact q11EdgeS003G023082P07LogUp_exact q11EdgeS003G023082P07LogY_exact q11EdgeS003G023082P07LogH0_exact q11EdgeS003G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07LogDown = N3.frac (110980575837) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G023082P07LogUp = N3.frac (887844606697) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P07LogY = N3.frac (-26458377635) (248419529309) := rfl
  have hBridge7 : q11EdgeS003G023082P07LogH0 = N3.frac (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124) (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699) := rfl
  have hBridge8 : q11EdgeS003G023082P07LogP6 = N3.frac (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625) (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (110980575837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110980575836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (248419529309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248419529308 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26458377635 : Int) * 1 < (0 : Int) * 248419529309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26458377634 rfl
  have hBridge16 : q11EdgeS003G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082P07LogY) = N3.frac (26458377635) (248419529309) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26458377635) (248419529309))
  have hInt18 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26458377635 : Int) * (88949362276438540802982760317126666632226907631605864388278251099325042109514413879390424111429765763527805360429124 : Int) * (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) = (-2353455817502434175433674006865229703884213183125291421465664235043295857745809388896597184743018062351012784049011048444241740 : Int) * 248419529309 * 88612000302353198068994955030024001279867271667237400908809291813593248681306756915780865740102352198123487798028699 := rfl
  have hBridge22 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0) = N3.frac (-2353455817502434175433674006865229703884213183125291421465664235043295857745809388896597184743018062351012784049011048444241740) (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2353455817502434175433674006865229703884213183125291421465664235043295857745809388896597184743018062351012784049011048444241740 : Int) * (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) = (-4706911635004868350867348013730459407768426366250582842931328470086591715491618777793194369486036124702025568098022096888483480 : Int) * 1 * 22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) = N3.frac (-4706911635004868350867348013730459407768426366250582842931328470086591715491618777793194369486036124702025568098022096888483480) (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13721909459681381942750129514455590611939840350361480904442528109027843605797579349369482898141974701103808410545904997130306660999113419588618921229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26458377635 : Int) * (117695139804508320869238319723605072640680182763242135643383348584655988554155160890929210376584996011400479880599883056640625 : Int) * (13721909459681381942750129514455590611939840350361480904442528109027843605797579349369482898141974701103808410545904997130306660999113419588618921229 : Int) = (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 248419529309 * 55236838656968868167151018351725181562745653734304736969943954709434947848170907949369279827379703446919746979504591124409498431810400881 := rfl
  have hBridge32 : ((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) = N3.frac (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875) (13721909459681381942750129514455590611939840350361480904442528109027843605797579349369482898141974701103808410545904997130306660999113419588618921229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (248419529309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26458377635 : Int) * (-26458377635 : Int) * (61712262542105110017481 : Int) = (700045747076268193225 : Int) * 248419529309 * 248419529309 := rfl
  have hBridge37 : (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) = N3.frac (700045747076268193225) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082P07LogY ^ 2) = (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogY) := pow_two q11EdgeS003G023082P07LogY
  have hBridge39 : (q11EdgeS003G023082P07LogY ^ 2) = N3.frac (700045747076268193225) (61712262542105110017481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 61712262542105110017481 - (700045747076268193225 : Int) * 1) * (61712262542105110017481 : Int) = (61012216795028841824256 : Int) * 1 * 61712262542105110017481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2)) = N3.frac (61012216795028841824256) (61712262542105110017481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13721909459681381942750129514455590611939840350361480904442528109027843605797579349369482898141974701103808410545904997130306660999113419588618921229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61712262542105110017481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13566252156524467273291276407253860192404775914816940919765892748577270027138828074760221367050131969224578034738498274075014554273647953830639304704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61012216795028841824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 61712262542105110017481 * (13566252156524467273291276407253860192404775914816940919765892748577270027138828074760221367050131969224578034738498274075014554273647953830639304704 : Int) = (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 13721909459681381942750129514455590611939840350361480904442528109027843605797579349369482898141974701103808410545904997130306660999113419588618921229 * (61012216795028841824256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))) = N3.frac (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875) (13566252156524467273291276407253860192404775914816940919765892748577270027138828074760221367050131969224578034738498274075014554273647953830639304704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13566252156524467273291276407253860192404775914816940919765892748577270027138828074760221367050131969224578034738498274075014554273647953830639304704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * (6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 : Int) = (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 1 * 13566252156524467273291276407253860192404775914816940919765892748577270027138828074760221367050131969224578034738498274075014554273647953830639304704 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2)))) = N3.frac (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875) (6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((887844606697 : Int) * 137438953472 - (110980575837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (887844606696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110980575837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (887844606696 : Int) = (1 : Int) * 1099511627776 * (110980575837 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) / q11EdgeS003G023082P07LogDown) = N3.frac (1) (887844606696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4706911635004868350867348013730459407768426366250582842931328470086591715491618777793194369486036124702025568098022096888483480 : Int) * 6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 - (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991) * (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) = (-15954395172809848392653275109692725241337290196794573202462179789011550744464963252671894233185679690871667827991161913051076375247394284644752156785 : Int) * 22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 * 6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) = N3.frac (-15954395172809848392653275109692725241337290196794573202462179789011550744464963252671894233185679690871667827991161913051076375247394284644752156785) (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15954395172809848392653275109692725241337290196794573202462179789011550744464963252671894233185679690871667827991161913051076375247394284644752156785 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872) * (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Int) = (17053774218092593931335082701016534892247750574329431054520429809086908055767200875068515807805249123175255662158839228763450923477103034973776199764587997598989787 : Int) * 74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogK : Rat) * L2.lo)) = N3.frac (17053774218092593931335082701016534892247750574329431054520429809086908055767200875068515807805249123175255662158839228763450923477103034973776199764587997598989787) (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4706911635004868350867348013730459407768426366250582842931328470086591715491618777793194369486036124702025568098022096888483480 : Int) * 6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 + (3114022454751801229058058918060011835528722938810678221796530325923670911730074895236388094196046386144602661901131416249435750732421875 : Int) * 22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991) * (8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208 : Int) = (-1772710574749037766516526164739271993904441104045882366423149429792447453032738054734870287276719905866594978610664517165472387121100744236515430615 : Int) * 22012951406239547149370574435254184360917441205569146810126933103978461805390409500059563221344750258541578351843694263653638991 * 6783126078262233636645638203626930096202387957408470459882946374288635013569414037380110683525065984612289017369249137037507277136823976915319652352 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) = N3.frac (-1772710574749037766516526164739271993904441104045882366423149429792447453032738054734870287276719905866594978610664517165472387121100744236515430615) (8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (887844606696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1772710574749037766516526164739271993904441104045882366423149429792447453032738054734870287276719905866594978610664517165472387121100744236515430615 : Int) * 887844606696 + (1 : Int) * 8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208) * (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) = (-15954395172657299981868081202343762039198502921944234568444858380473255611258760482887133096321764900276936930605559655664904596831048759517318485903 : Int) * 8290487428987174444789113359988470117580696392388130562079156679686109461029283823464579724308413981192797687895748945268064449833895971785390686208 * 887844606696 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) / q11EdgeS003G023082P07LogDown)) = N3.frac (-15954395172657299981868081202343762039198502921944234568444858380473255611258760482887133096321764900276936930605559655664904596831048759517318485903) (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15954395172657299981868081202343762039198502921944234568444858380473255611258760482887133096321764900276936930605559655664904596831048759517318485903 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872) * (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Int) = (17053774218165334682057876420408285119289895967267203264200771375206001144043546690680324642841135098538945139556938166378324312533979821031651952657323032420532773 : Int) * 74614386860884570003102020239896231058226267531493175058712410117174985149263554411181217518775725830735179191061740507412580048505063746068516175872 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) / q11EdgeS003G023082P07LogDown)) + ((q11EdgeS003G023082P07LogK : Rat) * L2.hi)) = N3.frac (17053774218165334682057876420408285119289895967267203264200771375206001144043546690680324642841135098538945139556938166378324312533979821031651952657323032420532773) (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (527020695550 : Int) * 35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 ≤ (17053774218092593931335082701016534892247750574329431054520429809086908055767200875068515807805249123175255662158839228763450923477103034973776199764587997598989787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17819532931924065234057942004767252223803898731055415887752556816659043849445898324939024997360027659051718256982023791396366411551525424964697242057640397569523712 rfl
  have hInt115 : (17053774218092593931335082701016534892247750574329431054520429809086908055767200875068515807805249123175255662158839228763450923477103034973776199764587997598989787 : Int) * 1099511627776 < ((527020695550 : Int)+1) * 35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17759379259888721823390454792363442670140969133311675795974903146746081362872309611911149677043985893964552948472678827876142232793311642672038757942359602430476287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogK : Rat) * L2.lo))) = N3.frac (527020695550) 1099511627776 := root129_rdn_cert (527020695550 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((527020695553 : Int)-1) * 35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 < (17053774218165334682057876420408285119289895967267203264200771375206001144043546690680324642841135098538945139556938166378324312533979821031651952657323032420532773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26641009781165662073853817171232717180183219943049972511574809453444643265235767989283923795011651452005699910898333542923689608024122497543864103356410606385102847 rfl
  have hInt119 : (17053774218165334682057876420408285119289895967267203264200771375206001144043546690680324642841135098538945139556938166378324312533979821031651952657323032420532773 : Int) * 1099511627776 ≤ (527020695553 : Int) * 35578912191812787057448396797130694893944867864367091683727459963405125212318207936850174674404013553016271205454702619272508644344837067636736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8937902410647124983594579625897977713761647921317119172152650509960481947082439947566250879392362101010571294556369076348819036320714570092871896643589393614897152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) / q11EdgeS003G023082P07LogDown)) + ((q11EdgeS003G023082P07LogK : Rat) * L2.hi))) = N3.frac (527020695553) 1099511627776 := root129_rup_cert (527020695553 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082P07LogPositive.lo = N3.frac (263510347775) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G023082P07LogPositive.hi = N3.frac (527020695553) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (527020695550 : Int) * 549755813888 = (263510347775 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogK : Rat) * L2.lo))) = q11EdgeS003G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (527020695553 : Int) * 1099511627776 = (527020695553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082P07LogY * q11EdgeS003G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P07LogY) * q11EdgeS003G023082P07LogP6) / ((1 : Rat) - (q11EdgeS003G023082P07LogY ^ 2))))) + ((q11EdgeS003G023082P07LogUp - q11EdgeS003G023082P07LogDown) / q11EdgeS003G023082P07LogDown)) + ((q11EdgeS003G023082P07LogK : Rat) * L2.hi))) = q11EdgeS003G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082P07LogValue : QI := ⟨((263510347775 : Rat) / 549755813888), ((527020695553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P07LogValue_exact : logI q11EdgeS003G023082P07LogArgument = q11EdgeS003G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P07LogArgument q11EdgeS003G023082P07LogK q11EdgeS003G023082P07LogPositive q11EdgeS003G023082P07LogValue q11EdgeS003G023082P07LogK_exact q11EdgeS003G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07LogArgument = N3.frac (658322637701309308749619933346442771304649) (407635181607766306883944964894454750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (407635181607766306883944964894454750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407635181607766306883944964894454750390624 rfl
  have hInt7 : (0 : Int) * 407635181607766306883944964894454750390625 < (658322637701309308749619933346442771304649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658322637701309308749619933346442771304648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P07LogPositive.lo = N3.frac (263510347775) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G023082P07LogPositive.hi = N3.frac (527020695553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P07LogValue.lo = N3.frac (263510347775) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G023082P07LogValue.hi = N3.frac (527020695553) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (263510347775 : Int) * 549755813888 = (263510347775 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G023082P07LogPositive.lo = q11EdgeS003G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (527020695553 : Int) * 1099511627776 = (527020695553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P07LogPositive.hi = q11EdgeS003G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P07AtanMagnitude : Rat := ((783706803403527479843 : Rat) / 210062571631250000000)
def q11EdgeS003G023082P07AtanReduced : Rat := ((210062571631250000000 : Rat) / 783706803403527479843)
def q11EdgeS003G023082P07AtanRatio : Rat := ((56543483121472520157 : Rat) / 3344889785245359919372)
def q11EdgeS003G023082P07AtanDown : Rat := ((18586626513 : Rat) / 1099511627776)
def q11EdgeS003G023082P07AtanUp : Rat := ((9293313257 : Rat) / 549755813888)
def q11EdgeS003G023082P07AtanIndex : Nat := 1
theorem q11EdgeS003G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P07AtanArgument = q11EdgeS003G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P07AtanArgument = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (210062571631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210062571631249999999 rfl
  have hInt5 : (0 : Int) * 210062571631250000000 ≤ (783706803403527479843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783706803403527479843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P07AtanMagnitude = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hInt8 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (783706803403527479843 : Int) * 210062571631250000000 = (783706803403527479843 : Int) * 210062571631250000000 := rfl
  have hBridge11 : q11EdgeS003G023082P07AtanArgument = q11EdgeS003G023082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P07AtanMagnitude = q11EdgeS003G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P07AtanMagnitude = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (210062571631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210062571631249999999 rfl
  have hInt5 : (1 : Int) * 210062571631250000000 < (783706803403527479843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573644231772277479842 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (210062571631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 210062571631250000000 * (783706803403527479843 : Int) = (210062571631250000000 : Int) * 1 * (783706803403527479843 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P07AtanMagnitude) = N3.frac (210062571631250000000) (783706803403527479843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P07AtanReduced = N3.frac (210062571631250000000) (783706803403527479843) := rfl
  have hInt14 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (210062571631250000000 : Int) * 783706803403527479843 = (210062571631250000000 : Int) * 783706803403527479843 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P07AtanMagnitude) = q11EdgeS003G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P07AtanIndex_exact : atIdx q11EdgeS003G023082P07AtanReduced = q11EdgeS003G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P07AtanReduced = N3.frac (210062571631250000000) (783706803403527479843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (783706803403527479843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783706803403527479842 rfl
  have hInt12 : (1 : Int) * 783706803403527479843 ≤ (210062571631250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896793769646472520157 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (783706803403527479843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783706803403527479842 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (210062571631250000000 : Int) * 8 < (3 : Int) * 783706803403527479843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670619837160582439528 rfl
  have hBridge25 : q11EdgeS003G023082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P07AtanIndex]
theorem q11EdgeS003G023082P07AtanRatio_exact : (q11EdgeS003G023082P07AtanReduced - (q11EdgeS003G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P07AtanReduced * ((q11EdgeS003G023082P07AtanIndex : Rat) / 4)) = q11EdgeS003G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P07AtanReduced = N3.frac (210062571631250000000) (783706803403527479843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3134827213614109919372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((210062571631250000000 : Int) * 4 - (1 : Int) * 783706803403527479843) * (3134827213614109919372 : Int) = (56543483121472520157 : Int) * 783706803403527479843 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P07AtanReduced - ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (56543483121472520157) (3134827213614109919372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210062571631250000000 : Int) * (1 : Int) * (783706803403527479843 : Int) = (52515642907812500000 : Int) * 783706803403527479843 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P07AtanReduced * ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (52515642907812500000) (783706803403527479843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 783706803403527479843 + (52515642907812500000 : Int) * 1) * (783706803403527479843 : Int) = (836222446311339979843 : Int) * 1 * 783706803403527479843 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P07AtanReduced * ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (836222446311339979843) (783706803403527479843) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3134827213614109919372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (783706803403527479843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3344889785245359919372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836222446311339979843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (56543483121472520157 : Int) * 783706803403527479843 * (3344889785245359919372 : Int) = (56543483121472520157 : Int) * 3134827213614109919372 * (836222446311339979843 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P07AtanReduced - ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P07AtanReduced * ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (56543483121472520157) (3344889785245359919372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P07AtanRatio = N3.frac (56543483121472520157) (3344889785245359919372) := rfl
  have hInt35 : (3344889785245359919372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3344889785245359919372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (56543483121472520157 : Int) * 3344889785245359919372 = (56543483121472520157 : Int) * 3344889785245359919372 := rfl
  have hBridge38 : ((q11EdgeS003G023082P07AtanReduced - ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P07AtanReduced * ((q11EdgeS003G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P07AtanDown_exact : rdn q11EdgeS003G023082P07AtanRatio = q11EdgeS003G023082P07AtanDown := by
  have hBridge1 : q11EdgeS003G023082P07AtanRatio = N3.frac (56543483121472520157) (3344889785245359919372) := rfl
  have hInt2 : 0 < (3344889785245359919372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18586626513 : Int) * 3344889785245359919372 ≤ (56543483121472520157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1510749288248883570996 rfl
  have hInt4 : (56543483121472520157 : Int) * 1099511627776 < ((18586626513 : Int)+1) * 3344889785245359919372 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834140496996476348375 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P07AtanRatio) = N3.frac (18586626513) 1099511627776 := root129_rdn_cert (18586626513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18586626513 : Int) * 1099511627776 = (18586626513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P07AtanRatio) = q11EdgeS003G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P07AtanUp_exact : rup q11EdgeS003G023082P07AtanRatio = q11EdgeS003G023082P07AtanUp := by
  have hBridge1 : q11EdgeS003G023082P07AtanRatio = N3.frac (56543483121472520157) (3344889785245359919372) := rfl
  have hInt2 : 0 < (3344889785245359919372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18586626514 : Int)-1) * 3344889785245359919372 < (56543483121472520157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1510749288248883570995 rfl
  have hInt4 : (56543483121472520157 : Int) * 1099511627776 ≤ (18586626514 : Int) * 3344889785245359919372 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1834140496996476348376 rfl
  have hBridge5 : (rup q11EdgeS003G023082P07AtanRatio) = N3.frac (18586626514) 1099511627776 := root129_rup_cert (18586626514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P07AtanUp = N3.frac (9293313257) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18586626514 : Int) * 549755813888 = (9293313257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P07AtanRatio) = q11EdgeS003G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P07AtanH0 : Rat := ((142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G023082P07AtanH1 : Rat := ((117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G023082P07AtanH2 : Rat := ((19431351567573285158876215832428965428199660714653519884906652630839850651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G023082P07AtanH3 : Rat := ((16072945714439820639256868977923698945855802002631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G023082P07AtanH4 : Rat := ((13295074851594717130915415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P07AtanP1 : Rat := ((345462685133754539169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082P07AtanP2 : Rat := ((119344466819823629482411094278311555210561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082P07AtanP3 : Rat := ((41229059963432546429294417418450545035774718114881287316963809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082P07AtanP4 : Rat := ((14243101760507983221631200335955165071401334464361956013131586491189143709045934721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082P07AtanP5 : Rat := ((4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082P07AtanP6 : Rat := ((1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082P07AtanH6_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 6 0 = q11EdgeS003G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P07AtanH5_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 5 1 = q11EdgeS003G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-345462685133754539169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH6)) = q11EdgeS003G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 5 0 q11EdgeS003G023082P07AtanH6 q11EdgeS003G023082P07AtanH5 q11EdgeS003G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91d00a33393ac006 : q11EdgeS003G023082P07AtanH4 = N3.frac (13295074851594717130915415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanH4_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 4 2 = q11EdgeS003G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH4 = N3.frac (13295074851594717130915415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91d00a33393ac006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-345462685133754539169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-345462685133754539169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH5) = N3.frac (-345462685133754539169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-345462685133754539169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295074851594717130915415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH5)) = N3.frac (13295074851594717130915415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295074851594717130915415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295074851594717130915415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH5)) = q11EdgeS003G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 4 1 q11EdgeS003G023082P07AtanH5 q11EdgeS003G023082P07AtanH4 q11EdgeS003G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d7d28e761cb2612 : q11EdgeS003G023082P07AtanH3 = N3.frac (16072945714439820639256868977923698945855802002631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanH3_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 3 3 = q11EdgeS003G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH3 = N3.frac (16072945714439820639256868977923698945855802002631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d7d28e761cb2612
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH4 = N3.frac (13295074851594717130915415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91d00a33393ac006
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-345462685133754539169 : Int) * (13295074851594717130915415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-510328028587351569094883136487752908493710015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH4) = N3.frac (-510328028587351569094883136487752908493710015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-510328028587351569094883136487752908493710015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072945714439820639256868977923698945855802002631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH4)) = N3.frac (16072945714439820639256868977923698945855802002631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072945714439820639256868977923698945855802002631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072945714439820639256868977923698945855802002631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH4)) = q11EdgeS003G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 3 2 q11EdgeS003G023082P07AtanH4 q11EdgeS003G023082P07AtanH3 q11EdgeS003G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d901caba4e09b6e5 : q11EdgeS003G023082P07AtanH2 = N3.frac (19431351567573285158876215832428965428199660714653519884906652630839850651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanH2_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 2 4 = q11EdgeS003G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH2 = N3.frac (19431351567573285158876215832428965428199660714653519884906652630839850651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d901caba4e09b6e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH3 = N3.frac (16072945714439820639256868977923698945855802002631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d7d28e761cb2612
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-345462685133754539169 : Int) * (16072945714439820639256868977923698945855802002631 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-793228997788493308011335148627649180532430195657730886203116675793377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH3) = N3.frac (-793228997788493308011335148627649180532430195657730886203116675793377) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-793228997788493308011335148627649180532430195657730886203116675793377 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431351567573285158876215832428965428199660714653519884906652630839850651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH3)) = N3.frac (19431351567573285158876215832428965428199660714653519884906652630839850651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431351567573285158876215832428965428199660714653519884906652630839850651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431351567573285158876215832428965428199660714653519884906652630839850651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH3)) = q11EdgeS003G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 2 3 q11EdgeS003G023082P07AtanH3 q11EdgeS003G023082P07AtanH2 q11EdgeS003G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc7943da9ab7b336 : q11EdgeS003G023082P07AtanH1 = N3.frac (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanH1_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 1 5 = q11EdgeS003G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH1 = N3.frac (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7943da9ab7b336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH2 = N3.frac (19431351567573285158876215832428965428199660714653519884906652630839850651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d901caba4e09b6e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-345462685133754539169 : Int) * (19431351567573285158876215832428965428199660714653519884906652630839850651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-6712806888311857499607619624171335667179147503349502200351377949921715852113803636265289649019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH2) = N3.frac (-6712806888311857499607619624171335667179147503349502200351377949921715852113803636265289649019) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-6712806888311857499607619624171335667179147503349502200351377949921715852113803636265289649019 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH2)) = N3.frac (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH2)) = q11EdgeS003G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 1 4 q11EdgeS003G023082P07AtanH2 q11EdgeS003G023082P07AtanH1 q11EdgeS003G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec1828a204baab0a : q11EdgeS003G023082P07AtanH0 = N3.frac (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanH0_exact : hsum (-q11EdgeS003G023082P07AtanDown ^ 2) 0 6 = q11EdgeS003G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge8 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (-345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P07AtanH0 = N3.frac (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec1828a204baab0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P07AtanH1 = N3.frac (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7943da9ab7b336
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-345462685133754539169 : Int) * (117459148554985118959227370980452852296147211287105853840486234296372319770378888840354118912564623 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-13525917617776574538951413316147475591972435244102895968947751679240124150251039001813268814570565627837954517765739429 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH1) = N3.frac (-13525917617776574538951413316147475591972435244102895968947751679240124150251039001813268814570565627837954517765739429) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-13525917617776574538951413316147475591972435244102895968947751679240124150251039001813268814570565627837954517765739429 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH1)) = N3.frac (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P07AtanDown ^ 2)) * q11EdgeS003G023082P07AtanH1)) = q11EdgeS003G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P07AtanDown ^ 2) 0 5 q11EdgeS003G023082P07AtanH1 q11EdgeS003G023082P07AtanH0 q11EdgeS003G023082P07AtanH1_exact hBridge33
theorem q11EdgeS003G023082P07AtanP0_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa9afa0079d4a2b6 : q11EdgeS003G023082P07AtanP1 = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP1_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP1 = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa9afa0079d4a2b6
  have hBridge2 : q11EdgeS003G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP0 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345462685133754539169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (345462685133754539169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP0 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 0 q11EdgeS003G023082P07AtanP0 q11EdgeS003G023082P07AtanP1 q11EdgeS003G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bed1df42383d3eb1 : q11EdgeS003G023082P07AtanP2 = N3.frac (119344466819823629482411094278311555210561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP2_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP2 = N3.frac (119344466819823629482411094278311555210561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bed1df42383d3eb1
  have hBridge2 : q11EdgeS003G023082P07AtanP1 = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa9afa0079d4a2b6
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345462685133754539169 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119344466819823629482411094278311555210561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP1 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (119344466819823629482411094278311555210561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119344466819823629482411094278311555210561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119344466819823629482411094278311555210561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP1 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 1 q11EdgeS003G023082P07AtanP1 q11EdgeS003G023082P07AtanP2 q11EdgeS003G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c1c24b5c64d6476 : q11EdgeS003G023082P07AtanP3 = N3.frac (41229059963432546429294417418450545035774718114881287316963809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP3_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP3 = N3.frac (41229059963432546429294417418450545035774718114881287316963809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c1c24b5c64d6476
  have hBridge2 : q11EdgeS003G023082P07AtanP2 = N3.frac (119344466819823629482411094278311555210561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bed1df42383d3eb1
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119344466819823629482411094278311555210561 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41229059963432546429294417418450545035774718114881287316963809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP2 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (41229059963432546429294417418450545035774718114881287316963809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41229059963432546429294417418450545035774718114881287316963809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41229059963432546429294417418450545035774718114881287316963809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP2 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 2 q11EdgeS003G023082P07AtanP2 q11EdgeS003G023082P07AtanP3 q11EdgeS003G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_540d12e8c6b88f5e : q11EdgeS003G023082P07AtanP4 = N3.frac (14243101760507983221631200335955165071401334464361956013131586491189143709045934721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP4_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP4 = N3.frac (14243101760507983221631200335955165071401334464361956013131586491189143709045934721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_540d12e8c6b88f5e
  have hBridge2 : q11EdgeS003G023082P07AtanP3 = N3.frac (41229059963432546429294417418450545035774718114881287316963809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c1c24b5c64d6476
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41229059963432546429294417418450545035774718114881287316963809 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14243101760507983221631200335955165071401334464361956013131586491189143709045934721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP3 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (14243101760507983221631200335955165071401334464361956013131586491189143709045934721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14243101760507983221631200335955165071401334464361956013131586491189143709045934721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14243101760507983221631200335955165071401334464361956013131586491189143709045934721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP3 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 3 q11EdgeS003G023082P07AtanP3 q11EdgeS003G023082P07AtanP4 q11EdgeS003G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f9873aa1f3060cd5 : q11EdgeS003G023082P07AtanP5 = N3.frac (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP5_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP5 = N3.frac (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9873aa1f3060cd5
  have hBridge2 : q11EdgeS003G023082P07AtanP4 = N3.frac (14243101760507983221631200335955165071401334464361956013131586491189143709045934721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_540d12e8c6b88f5e
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14243101760507983221631200335955165071401334464361956013131586491189143709045934721 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP4 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP4 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 4 q11EdgeS003G023082P07AtanP4 q11EdgeS003G023082P07AtanP5 q11EdgeS003G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36daa79b2b710eb7 : q11EdgeS003G023082P07AtanP6 = N3.frac (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanP6_exact : (q11EdgeS003G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P07AtanP6 = N3.frac (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36daa79b2b710eb7
  have hBridge2 : q11EdgeS003G023082P07AtanP5 = N3.frac (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9873aa1f3060cd5
  have hBridge3 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18586626513 : Int) * (18586626513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345462685133754539169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P07AtanDown ^ 2) = (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanDown) := pow_two q11EdgeS003G023082P07AtanDown
  have hBridge10 : (q11EdgeS003G023082P07AtanDown ^ 2) = N3.frac (345462685133754539169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4920460178818394359993582446986838558592522802212128608480704007707794292264736992670540300260211586849 : Int) * (345462685133754539169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P07AtanP5 * (q11EdgeS003G023082P07AtanDown ^ 2)) = N3.frac (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P07AtanP5 * (q11EdgeS003G023082P07AtanDown ^ 2)) = q11EdgeS003G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P07AtanDown ^ 2) 5 q11EdgeS003G023082P07AtanP5 q11EdgeS003G023082P07AtanP6 q11EdgeS003G023082P07AtanP5_exact hBridge19
def q11EdgeS003G023082P07AtanSeries : QI := ⟨((3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333 : Rat) / (55 * 2 ^ 520)), ((3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS003G023082P07AtanShifted : QI := ⟨((4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821 : Rat) / (5245208740234375 * 2 ^ 520)), ((4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS003G023082P07AtanPositive : QI := ⟨((23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Rat) / (5245208740234375 * 2 ^ 520)), ((23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS003G023082P07AtanValue : QI := ⟨((719583540567 : Rat) / 549755813888), ((89947942571 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_bb60ceffc7247ecf : q11EdgeS003G023082P07AtanSeries.lo = N3.frac (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_358b762f5cda85e3 : q11EdgeS003G023082P07AtanSeries.hi = N3.frac (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanSeries_exact : atser q11EdgeS003G023082P07AtanRatio = q11EdgeS003G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P07AtanRatio q11EdgeS003G023082P07AtanDown q11EdgeS003G023082P07AtanUp q11EdgeS003G023082P07AtanH0 q11EdgeS003G023082P07AtanP6 q11EdgeS003G023082P07AtanSeries
    q11EdgeS003G023082P07AtanDown_exact q11EdgeS003G023082P07AtanUp_exact q11EdgeS003G023082P07AtanH0_exact q11EdgeS003G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07AtanDown = N3.frac (18586626513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P07AtanUp = N3.frac (9293313257) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082P07AtanH0 = N3.frac (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec1828a204baab0a
  have hBridge7 : q11EdgeS003G023082P07AtanP6 = N3.frac (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36daa79b2b710eb7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18586626513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18586626513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (18586626513 : Int) * (142010217377162195856536603046849505612541846170363190309717316858056379086776014665628681161593010163346836503983346396251 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2639490871419256190208401970545529602139012583352039987849856563049172553183049801876650875091288280017540772179613096239021840402763 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) = N3.frac (2639490871419256190208401970545529602139012583352039987849856563049172553183049801876650875091288280017540772179613096239021840402763) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18586626513 : Int) * (1699835385468316526709509247466393718107034712188668981310065573002893101413098221878108570332233941964513721150422215788481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31594205443280986876815037228177551557464859553377239146198366252944109944429489176232809407629624604236134034686726417118388154596753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) = N3.frac (31594205443280986876815037228177551557464859553377239146198366252944109944429489176232809407629624604236134034686726417118388154596753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31594205443280986876815037228177551557464859553377239146198366252944109944429489176232809407629624604236134034686726417118388154596753 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2430323495636998990524233632936734735189604581029018395861412788688008457263806859710216108279201892633548771898978955162952934968981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat)) = N3.frac (2430323495636998990524233632936734735189604581029018395861412788688008457263806859710216108279201892633548771898978955162952934968981) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((2639490871419256190208401970545529602139012583352039987849856563049172553183049801876650875091288280017540772179613096239021840402763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2430323495636998990524233632936734735189604581029018395861412788688008457263806859710216108279201892633548771898978955162952934968981 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) - ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat))) = N3.frac (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((2639490871419256190208401970545529602139012583352039987849856563049172553183049801876650875091288280017540772179613096239021840402763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2430323495636998990524233632936734735189604581029018395861412788688008457263806859710216108279201892633548771898978955162952934968981 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (3190948665095856078063548546212769936392108430737192077643963161777040227966164072369077184056854847196372372770613916323724792665934951664828499587446858243 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) + ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat))) = N3.frac (3190948665095856078063548546212769936392108430737192077643963161777040227966164072369077184056854847196372372770613916323724792665934951664828499587446858243) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9293313257 : Int) * 1099511627776 - (18586626513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082P07AtanUp - q11EdgeS003G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((3190948665095856078063548546212769936392108430737192077643963161777040227966164072369077184056854847196372372770613916323724792665934951664828499587446858243 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) + ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P07AtanUp - q11EdgeS003G023082P07AtanDown)) = N3.frac (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082P07AtanSeries.lo = N3.frac (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb60ceffc7247ecf
  have hBridge52 : q11EdgeS003G023082P07AtanSeries.hi = N3.frac (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358b762f5cda85e3
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) - ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat))) = q11EdgeS003G023082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanH0) + ((q11EdgeS003G023082P07AtanDown * q11EdgeS003G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P07AtanUp - q11EdgeS003G023082P07AtanDown)) = q11EdgeS003G023082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1168ab29be3f252f : q11EdgeS003G023082P07AtanShifted.lo = N3.frac (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76060c0483f4175f : q11EdgeS003G023082P07AtanShifted.hi = N3.frac (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanShifted_exact : atanS q11EdgeS003G023082P07AtanReduced = q11EdgeS003G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P07AtanReduced q11EdgeS003G023082P07AtanRatio q11EdgeS003G023082P07AtanIndex q11EdgeS003G023082P07AtanSeries q11EdgeS003G023082P07AtanShifted
    q11EdgeS003G023082P07AtanIndex_exact q11EdgeS003G023082P07AtanRatio_exact q11EdgeS003G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P07AtanSeries.lo = N3.frac (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb60ceffc7247ecf
  have hBridge9 : q11EdgeS003G023082P07AtanSeries.hi = N3.frac (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358b762f5cda85e3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((244978663126864154172 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (3190948665095856078063281210628249866503150765037569036823092305273127035942619316962321503126555828441804248998703204115535102301026063979760574764600270333 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P07AtanSeries.lo) = N3.frac (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((244978663126864154174 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (3190948665267552248330928118938757784030732577553364975490536575074293860745559518004164293163471682864864431184404397535402156925184590327189355279292817923 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P07AtanSeries.hi) = N3.frac (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P07AtanShifted.lo = N3.frac (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1168ab29be3f252f
  have hBridge21 : q11EdgeS003G023082P07AtanShifted.hi = N3.frac (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76060c0483f4175f
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P07AtanSeries.lo) = q11EdgeS003G023082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P07AtanSeries.hi) = q11EdgeS003G023082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b3b92ebc39845bd : q11EdgeS003G023082P07AtanPositive.lo = N3.frac (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a95cdd9525637e45 : q11EdgeS003G023082P07AtanPositive.hi = N3.frac (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P07AtanPositive_exact : atanP q11EdgeS003G023082P07AtanMagnitude = q11EdgeS003G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P07AtanMagnitude q11EdgeS003G023082P07AtanReduced q11EdgeS003G023082P07AtanShifted q11EdgeS003G023082P07AtanPositive
    q11EdgeS003G023082P07AtanReduced_exact q11EdgeS003G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07AtanMagnitude = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (210062571631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210062571631249999999 rfl
  have hInt7 : (1 : Int) * 210062571631250000000 < (783706803403527479843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573644231772277479842 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P07AtanShifted.lo = N3.frac (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1168ab29be3f252f
  have hBridge24 : q11EdgeS003G023082P07AtanShifted.hi = N3.frac (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76060c0483f4175f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt32 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt33 : ((157079632679489661923 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (4714822281283011923361679317128170610459367714202600966715777346006608668618280012561889495672258000124873443939095013767483482867473721890616217232296148535288779151426707 : Int) * 100000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Int) * 100000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P07AtanShifted.hi) = N3.frac (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (4714822281266637700544715093302936058853038143769435171807514786944695309708707822153464387227682982454261016950294851076022076946425560046413175215820760675973710758099821 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P07AtanShifted.lo) = N3.frac (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P07AtanPositive.lo = N3.frac (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3b92ebc39845bd
  have hBridge46 : q11EdgeS003G023082P07AtanPositive.hi = N3.frac (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95cdd9525637e45
  have hInt47 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt48 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt49 : (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P07AtanShifted.hi) = q11EdgeS003G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P07AtanShifted.lo) = q11EdgeS003G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P07AtanValue_exact : atanI q11EdgeS003G023082P07AtanArgument = q11EdgeS003G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P07AtanArgument q11EdgeS003G023082P07AtanMagnitude q11EdgeS003G023082P07AtanPositive q11EdgeS003G023082P07AtanValue
    q11EdgeS003G023082P07AtanMagnitude_exact q11EdgeS003G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07AtanArgument = N3.frac (783706803403527479843) (210062571631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (210062571631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210062571631249999999 rfl
  have hInt7 : (0 : Int) * 210062571631250000000 ≤ (783706803403527479843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783706803403527479843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P07AtanPositive.lo = N3.frac (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3b92ebc39845bd
  have hBridge10 : q11EdgeS003G023082P07AtanPositive.hi = N3.frac (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95cdd9525637e45
  have hInt11 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt12 : (1439167081134 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12099294512403495623582679529632870080847757386576470977851768665862038022753675299298023530044817150150971414730301720893365121012525294194230018627090899234379972118315008 rfl
  have hInt13 : (23565242405481941593088831828006626040248120459096454659520831111469114352364261687814918743277543405841764927242654796257216413908755942831122210092020022580077423207725933 : Int) * 1099511627776 < ((1439167081134 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5904353831025284661489863802918925256343773866660385364306333858666697857472034752559961977747655714178905347971278669657329789989844367599076883114477100765620027881684991 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P07AtanPositive.lo) = N3.frac (1439167081134) 1099511627776 := root129_rdn_cert (1439167081134 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1439167081136 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12099294650998072663300499800585823444440791604941690144495528889293356203737697272696772324830272777376314511389337044813278872133118322607572825480169166805027018856464383 rfl
  have hInt17 : (23565242405498315815995814293549004493279812746192379431115051326797211992984624390845987531123246973771667281770417323270327203643312006628078726663507258748359026109760659 : Int) * 1099511627776 ≤ (1439167081136 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5904353692430707621772043531965971892750739648295166197662573635235379676488012779161213182962200086953562251312243345737416038869251339185734076261398833194972981143535616 rfl
  have hBridge18 : (rup q11EdgeS003G023082P07AtanPositive.hi) = N3.frac (1439167081136) 1099511627776 := root129_rup_cert (1439167081136 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P07AtanValue.lo = N3.frac (719583540567) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082P07AtanValue.hi = N3.frac (89947942571) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439167081134 : Int) * 549755813888 = (719583540567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P07AtanPositive.lo) = q11EdgeS003G023082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1439167081136 : Int) * 68719476736 = (89947942571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P07AtanPositive.hi) = q11EdgeS003G023082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P07 : EV := ⟨⟨((-552678346503 : Rat) / 1099511627776), ((-552678346499 : Rat) / 1099511627776)⟩, ⟨((263510347775 : Rat) / 1099511627776), ((527020695553 : Rat) / 2199023255552)⟩, ⟨((719583540567 : Rat) / 549755813888), ((89947942571 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G023082P07AtU_exact : edge q11EdgeS003G023082P07U q11EdgeS003G023082Y = q11EdgeS003G023082P07 := by
  refine q11Edge082_exact q11EdgeS003G023082P07U q11EdgeS003G023082Y q11EdgeS003G023082P07LogArgument q11EdgeS003G023082P07AtanArgument q11EdgeS003G023082P07LogValue q11EdgeS003G023082P07AtanValue q11EdgeS003G023082P07
    q11EdgeS003G023082P07LogArgument_exact q11EdgeS003G023082P07AtanArgument_exact q11EdgeS003G023082P07LogValue_exact q11EdgeS003G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P07U = N3.frac (783706803403527479843) (638463140367371800625) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (638463140367371800625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638463140367371800624 rfl
  have hInt18 : (0 : Int) * 638463140367371800625 ≤ (783706803403527479843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783706803403527479843 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P07LogValue.lo = N3.frac (263510347775) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G023082P07LogValue.hi = N3.frac (527020695553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (263510347775 : Int) * (1099511627776 : Int) = (263510347775 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) = N3.frac (263510347775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (527020695553 : Int) * (2199023255552 : Int) = (527020695553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) = N3.frac (527020695553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P07AtanValue.lo = N3.frac (719583540567) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082P07AtanValue.hi = N3.frac (89947942571) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((263510347775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-836001280001 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-836001280001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (783706803403527479843 : Int) * (-836001280001 : Int) * (701997646740305743144193884160000 : Int) = (-655179890790841036467325726519843 : Int) * 638463140367371800625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (-655179890790841036467325726519843) (701997646740305743144193884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (719583540567 : Int) * (4387485292126910894651211776 : Int) = (1889469612937799096748984375 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.lo) = N3.frac (1889469612937799096748984375) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-655179890790841036467325726519843 : Int) * 4387485292126910894651211776 + (1889469612937799096748984375 : Int) * 701997646740305743144193884160000) * (701997646740305743144193884160000 : Int) = (-352864752720793180987488226519843 : Int) * 701997646740305743144193884160000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.lo)) = N3.frac (-352864752720793180987488226519843) (701997646740305743144193884160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((527020695553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1672002559999 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1672002559999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (638463140367371800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (783706803403527479843 : Int) * (-1672002559999 : Int) * (1403995293480611486288387768320000 : Int) = (-1310359781579330952524440870600157 : Int) * 638463140367371800625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1310359781579330952524440870600157) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (548435661515863861831401472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (89947942571 : Int) * (548435661515863861831401472 : Int) = (236183701617553109861796875 : Int) * 1021541024587794881 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.hi) = N3.frac (236183701617553109861796875) (548435661515863861831401472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (548435661515863861831401472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1310359781579330952524440870600157 : Int) * 548435661515863861831401472 + (236183701617553109861796875 : Int) * 1403995293480611486288387768320000) * (1403995293480611486288387768320000 : Int) = (-705729505438394991278240870600157 : Int) * 1403995293480611486288387768320000 * 548435661515863861831401472 := rfl
  have hBridge77 : ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.hi)) = N3.frac (-705729505438394991278240870600157) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (701997646740305743144193884160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-552678346503 : Int) * 701997646740305743144193884160000 ≤ (-352864752720793180987488226519843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614250696213549171925934598520832 rfl
  have hInt80 : (-352864752720793180987488226519843 : Int) * 1099511627776 < ((-552678346503 : Int)+1) * 701997646740305743144193884160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87746950526756571218259285639167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.lo))) = N3.frac (-552678346503) 1099511627776 := root129_rdn_cert (-552678346503 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1403995293480611486288387768320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-552678346499 : Int)-1) * 1403995293480611486288387768320000 < (-705729505438394991278240870600157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525464701589631382532677768839167 rfl
  have hInt84 : (-705729505438394991278240870600157 : Int) * 1099511627776 ≤ (-552678346499 : Int) * 1403995293480611486288387768320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 878530591890980103755709999480832 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.hi))) = N3.frac (-552678346499) 1099511627776 := root129_rup_cert (-552678346499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P07.g.lo = N3.frac (-552678346503) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-552678346503 : Int) * 1099511627776 = (-552678346503 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.lo))) = q11EdgeS003G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P07.g.hi = N3.frac (-552678346499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-552678346499 : Int) * 1099511627776 = (-552678346499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P07AtanValue.hi))) = q11EdgeS003G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P07.l.lo = N3.frac (263510347775) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (263510347775 : Int) * 1099511627776 = (263510347775 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.lo) = q11EdgeS003G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P07.l.hi = N3.frac (527020695553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (527020695553 : Int) * 2199023255552 = (527020695553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P07LogValue.hi) = q11EdgeS003G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P07.a.lo = N3.frac (719583540567) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (719583540567 : Int) * 549755813888 = (719583540567 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082P07AtanValue.lo = q11EdgeS003G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P07.a.hi = N3.frac (89947942571) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (89947942571 : Int) * 68719476736 = (89947942571 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G023082P07AtanValue.hi = q11EdgeS003G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P07_exact : edge (q11EdgeS003G023082X - pinnedEdge 7) q11EdgeS003G023082Y = q11EdgeS003G023082P07 := by
  rw [q11EdgeS003G023082P07U_exact]
  exact q11EdgeS003G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
