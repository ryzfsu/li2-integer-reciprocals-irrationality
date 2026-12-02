/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P05U : Rat := ((6105778242851093573 : Rat) / 4019334527066822500)
def q11EdgeS002G010082P05LogArgument : Rat := ((37686096724438283293583237602001906329 : Rat) / 16155050040471477691865380246506250000)
def q11EdgeS002G010082P05AtanArgument : Rat := ((24719749971057059 : Rat) / 2578311000000000)
theorem q11EdgeS002G010082P05U_exact : q11EdgeS002G010082X - pinnedEdge 5 = q11EdgeS002G010082P05U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (28 : Int) * 8038669054133645000) * (4019334527066822500 : Int) = (6105778242851093573 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 5) = N3.frac (6105778242851093573) (4019334527066822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P05U = N3.frac (6105778242851093573) (4019334527066822500) := rfl
  have hInt9 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6105778242851093573 : Int) * 4019334527066822500 = (6105778242851093573 : Int) * 4019334527066822500 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 5) = q11EdgeS002G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P05LogArgument_exact : q11EdgeS002G010082P05U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P05LogArgument := by
  have hBridge1 : q11EdgeS002G010082P05U = N3.frac (6105778242851093573) (4019334527066822500) := rfl
  have hInt2 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6105778242851093573 : Int) * (6105778242851093573 : Int) * (16155050040471477691865380246506250000 : Int) = (37280527950873787804583237602001906329 : Int) * 4019334527066822500 * 4019334527066822500 := rfl
  have hBridge6 : (q11EdgeS002G010082P05U * q11EdgeS002G010082P05U) = N3.frac (37280527950873787804583237602001906329) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05U ^ 2) = (q11EdgeS002G010082P05U * q11EdgeS002G010082P05U) := pow_two q11EdgeS002G010082P05U
  have hBridge8 : (q11EdgeS002G010082P05U ^ 2) = N3.frac (37280527950873787804583237602001906329) (16155050040471477691865380246506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37280527950873787804583237602001906329 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 16155050040471477691865380246506250000) * (16155050040471477691865380246506250000 : Int) = (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P05U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P05LogArgument = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := rfl
  have hInt23 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 = (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P05U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P05AtanArgument_exact : q11EdgeS002G010082P05U / q11EdgeS002G010082Y = q11EdgeS002G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P05U = N3.frac (6105778242851093573) (4019334527066822500) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6105778242851093573 : Int) * 1607733810826729 * (2578311000000000 : Int) = (24719749971057059 : Int) * 4019334527066822500 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P05U / q11EdgeS002G010082Y) = N3.frac (24719749971057059) (2578311000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P05AtanArgument = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hInt10 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24719749971057059 : Int) * 2578311000000000 = (24719749971057059 : Int) * 2578311000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P05U / q11EdgeS002G010082Y) = q11EdgeS002G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P05LogK : Int := 1
def q11EdgeS002G010082P05LogDown : Rat := ((80153538387 : Rat) / 68719476736)
def q11EdgeS002G010082P05LogUp : Rat := ((1282456614193 : Rat) / 1099511627776)
def q11EdgeS002G010082P05LogY : Rat := ((11434061651 : Rat) / 148873015123)
theorem q11EdgeS002G010082P05LogK_exact : logRed q11EdgeS002G010082P05LogArgument = q11EdgeS002G010082P05LogK := by
  have hBridge1 : q11EdgeS002G010082P05LogArgument = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := rfl
  have hInt2 : (16155050040471477691865380246506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3067583467313692228074074295962377769 : Int) * 37686096724438283293583237602001906329 + (-7155981997570939276825502519429818504 : Int) * 16155050040471477691865380246506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P05LogArgument.num = (37686096724438283293583237602001906329 : Int) ∧ q11EdgeS002G010082P05LogArgument.den = (16155050040471477691865380246506250000 : Nat) := N3.canonical hInt2 (3067583467313692228074074295962377769) (-7155981997570939276825502519429818504) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 37686096724438283293583237602001906329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37686096724438283293583237602001906329 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37686096724438283293583237602001906329 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16155050040471477691865380246506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16155050040471477691865380246506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16155050040471477691865380246506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32310100080942955383730760493012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37686096724438283293583237602001906329 : Int) * 1 * (32310100080942955383730760493012500000 : Int) = (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P05LogArgument / pow2z (1 : Int)) = N3.frac (37686096724438283293583237602001906329) (32310100080942955383730760493012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32310100080942955383730760493012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32310100080942955383730760493012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37686096724438283293583237602001906329 : Int) * 3 ≤ (4 : Int) * 32310100080942955383730760493012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16182110150456971654173329166044281013 rfl
  have hBridge42 : (q11EdgeS002G010082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32310100080942955383730760493012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32310100080942955383730760493012499999 rfl
  have hInt45 : (2 : Int) * 32310100080942955383730760493012500000 ≤ (37686096724438283293583237602001906329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48438090011428939113288191819980718987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37686096724438283293583237602001906329 : Int) - (Nat.log2 16155050040471477691865380246506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G010082P05LogDown_exact : rdn (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK) = q11EdgeS002G010082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogArgument = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := rfl
  have hInt10 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32310100080942955383730760493012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37686096724438283293583237602001906329 : Int) * 1 * (32310100080942955383730760493012500000 : Int) = (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK) = N3.frac (37686096724438283293583237602001906329) (32310100080942955383730760493012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32310100080942955383730760493012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282456614192 : Int) * 32310100080942955383730760493012500000 ≤ (37686096724438283293583237602001906329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150879265262848335199439720466594304 rfl
  have hInt18 : (37686096724438283293583237602001906329 : Int) * 1099511627776 < ((1282456614192 : Int)+1) * 32310100080942955383730760493012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32159220815680107048531320772545905695 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK)) = N3.frac (1282456614192) 1099511627776 := root129_rdn_cert (1282456614192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P05LogDown = N3.frac (80153538387) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282456614192 : Int) * 68719476736 = (80153538387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK)) = q11EdgeS002G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P05LogUp_exact : rup (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK) = q11EdgeS002G010082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogArgument = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := rfl
  have hInt10 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32310100080942955383730760493012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37686096724438283293583237602001906329 : Int) * 1 * (32310100080942955383730760493012500000 : Int) = (37686096724438283293583237602001906329 : Int) * 16155050040471477691865380246506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK) = N3.frac (37686096724438283293583237602001906329) (32310100080942955383730760493012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32310100080942955383730760493012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282456614193 : Int)-1) * 32310100080942955383730760493012500000 < (37686096724438283293583237602001906329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150879265262848335199439720466594303 rfl
  have hInt18 : (37686096724438283293583237602001906329 : Int) * 1099511627776 ≤ (1282456614193 : Int) * 32310100080942955383730760493012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32159220815680107048531320772545905696 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK)) = N3.frac (1282456614193) 1099511627776 := root129_rup_cert (1282456614193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P05LogUp = N3.frac (1282456614193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282456614193 : Int) * 1099511627776 = (1282456614193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P05LogArgument / pow2z q11EdgeS002G010082P05LogK)) = q11EdgeS002G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P05LogY_exact : logCoordinate q11EdgeS002G010082P05LogDown = q11EdgeS002G010082P05LogY := by
  have hBridge1 : q11EdgeS002G010082P05LogDown = N3.frac (80153538387) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((80153538387 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (11434061651 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P05LogDown - (1 : Rat)) = N3.frac (11434061651) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((80153538387 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148873015123 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P05LogDown + (1 : Rat)) = N3.frac (148873015123) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11434061651 : Int) * 68719476736 * (148873015123 : Int) = (11434061651 : Int) * 68719476736 * (148873015123 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P05LogDown - (1 : Rat)) / (q11EdgeS002G010082P05LogDown + (1 : Rat))) = N3.frac (11434061651) (148873015123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P05LogDown = ((q11EdgeS002G010082P05LogDown - (1 : Rat)) / (q11EdgeS002G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P05LogDown = N3.frac (11434061651) (148873015123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt23 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11434061651 : Int) * 148873015123 = (11434061651 : Int) * 148873015123 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P05LogDown = q11EdgeS002G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P05LogH0 : Rat := ((2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756 : Rat) / 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255)
def q11EdgeS002G010082P05LogH1 : Rat := ((39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701 : Rat) / 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095)
def q11EdgeS002G010082P05LogH2 : Rat := ((1082344582791215831929529154335891591394154002106728545014230620645536 : Rat) / 5388912155614974358824043264876702715157796668764742561327830676536055)
def q11EdgeS002G010082P05LogH3 : Rat := ((6979087701167698471222899179987236468376610665 : Rat) / 48629424666263633161058589206603936251895757459)
def q11EdgeS002G010082P05LogH4 : Rat := ((244971560842492673368628 : Rat) / 2194154288549485683807771)
def q11EdgeS002G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P05LogP1 : Rat := ((130737765838868845801 : Rat) / 22163174631812986705129)
def q11EdgeS002G010082P05LogP2 : Rat := ((17092363416538901760005689985501915331601 : Rat) / 491206309760238718798571608147514507594906641)
def q11EdgeS002G010082P05LogP3 : Rat := ((2234617405984311222900935809619503475003364749659957051457401 : Rat) / 10886691223464594664290996494700409525571306401544934467328950861689)
def q11EdgeS002G010082P05LogP4 : Rat := ((292148887163037398511368950026998246309975627905108537042188078432066141789223201 : Rat) / 241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881)
def q11EdgeS002G010082P05LogP5 : Rat := ((38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001 : Rat) / 5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649)
def q11EdgeS002G010082P05LogP6 : Rat := ((4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801 : Rat) / 118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721)
theorem q11EdgeS002G010082P05LogH6_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 6 0 = q11EdgeS002G010082P05LogH6 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P05LogH5_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 5 1 = q11EdgeS002G010082P05LogH5 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22163174631812986705129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH6)) = q11EdgeS002G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 5 0 q11EdgeS002G010082P05LogH6 q11EdgeS002G010082P05LogH5 q11EdgeS002G010082P05LogH6_exact hBridge32
theorem q11EdgeS002G010082P05LogH4_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 4 2 = q11EdgeS002G010082P05LogH4 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH4 = N3.frac (244971560842492673368628) (2194154288549485683807771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243794920949942853756419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (1 : Int) * (243794920949942853756419 : Int) = (130737765838868845801 : Int) * 22163174631812986705129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH5) = N3.frac (130737765838868845801) (243794920949942853756419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243794920949942853756419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2194154288549485683807771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243794920949942853756419 + (130737765838868845801 : Int) * 9) * (2194154288549485683807771 : Int) = (244971560842492673368628 : Int) * 9 * 243794920949942853756419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH5)) = N3.frac (244971560842492673368628) (2194154288549485683807771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2194154288549485683807771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2194154288549485683807771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244971560842492673368628 : Int) * 2194154288549485683807771 = (244971560842492673368628 : Int) * 2194154288549485683807771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH5)) = q11EdgeS002G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 4 1 q11EdgeS002G010082P05LogH5 q11EdgeS002G010082P05LogH4 q11EdgeS002G010082P05LogH5_exact hBridge32
theorem q11EdgeS002G010082P05LogH3_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 3 3 = q11EdgeS002G010082P05LogH3 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH3 = N3.frac (6979087701167698471222899179987236468376610665) (48629424666263633161058589206603936251895757459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH4 = N3.frac (244971560842492673368628) (2194154288549485683807771) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2194154288549485683807771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (244971560842492673368628 : Int) * (48629424666263633161058589206603936251895757459 : Int) = (32027034558608019643100721900959860962931028 : Int) * 22163174631812986705129 * 2194154288549485683807771 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH4) = N3.frac (32027034558608019643100721900959860962931028) (48629424666263633161058589206603936251895757459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48629424666263633161058589206603936251895757459 + (32027034558608019643100721900959860962931028 : Int) * 7) * (48629424666263633161058589206603936251895757459 : Int) = (6979087701167698471222899179987236468376610665 : Int) * 7 * 48629424666263633161058589206603936251895757459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH4)) = N3.frac (6979087701167698471222899179987236468376610665) (48629424666263633161058589206603936251895757459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6979087701167698471222899179987236468376610665 : Int) * 48629424666263633161058589206603936251895757459 = (6979087701167698471222899179987236468376610665 : Int) * 48629424666263633161058589206603936251895757459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH4)) = q11EdgeS002G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 3 2 q11EdgeS002G010082P05LogH4 q11EdgeS002G010082P05LogH3 q11EdgeS002G010082P05LogH4_exact hBridge32
theorem q11EdgeS002G010082P05LogH2_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 2 4 = q11EdgeS002G010082P05LogH2 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH2 = N3.frac (1082344582791215831929529154335891591394154002106728545014230620645536) (5388912155614974358824043264876702715157796668764742561327830676536055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH3 = N3.frac (6979087701167698471222899179987236468376610665) (48629424666263633161058589206603936251895757459) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48629424666263633161058589206603936251895757459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077782431122994871764808652975340543031559333752948512265566135307211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (6979087701167698471222899179987236468376610665 : Int) * (1077782431122994871764808652975340543031559333752948512265566135307211 : Int) = (912430333644192032944100272110209672518933670756006549732897067665 : Int) * 22163174631812986705129 * 48629424666263633161058589206603936251895757459 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH3) = N3.frac (912430333644192032944100272110209672518933670756006549732897067665) (1077782431122994871764808652975340543031559333752948512265566135307211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077782431122994871764808652975340543031559333752948512265566135307211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5388912155614974358824043264876702715157796668764742561327830676536055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077782431122994871764808652975340543031559333752948512265566135307211 + (912430333644192032944100272110209672518933670756006549732897067665 : Int) * 5) * (5388912155614974358824043264876702715157796668764742561327830676536055 : Int) = (1082344582791215831929529154335891591394154002106728545014230620645536 : Int) * 5 * 1077782431122994871764808652975340543031559333752948512265566135307211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH3)) = N3.frac (1082344582791215831929529154335891591394154002106728545014230620645536) (5388912155614974358824043264876702715157796668764742561327830676536055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5388912155614974358824043264876702715157796668764742561327830676536055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5388912155614974358824043264876702715157796668764742561327830676536055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1082344582791215831929529154335891591394154002106728545014230620645536 : Int) * 5388912155614974358824043264876702715157796668764742561327830676536055 = (1082344582791215831929529154335891591394154002106728545014230620645536 : Int) * 5388912155614974358824043264876702715157796668764742561327830676536055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH3)) = q11EdgeS002G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 2 3 q11EdgeS002G010082P05LogH3 q11EdgeS002G010082P05LogH2 q11EdgeS002G010082P05LogH3_exact hBridge32
theorem q11EdgeS002G010082P05LogH1_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 1 5 = q11EdgeS002G010082P05LogH1 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH1 = N3.frac (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701) (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH2 = N3.frac (1082344582791215831929529154335891591394154002106728545014230620645536) (5388912155614974358824043264876702715157796668764742561327830676536055) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5388912155614974358824043264876702715157796668764742561327830676536055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (1082344582791215831929529154335891591394154002106728545014230620645536 : Int) * (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) = (141503312621926170424114391032416650408293902242314053642978701509867947727992665862994336 : Int) * 22163174631812986705129 * 5388912155614974358824043264876702715157796668764742561327830676536055 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH2) = N3.frac (141503312621926170424114391032416650408293902242314053642978701509867947727992665862994336) (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 + (141503312621926170424114391032416650408293902242314053642978701509867947727992665862994336 : Int) * 3) * (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) = (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701 : Int) * 3 * 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH2)) = N3.frac (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701) (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701 : Int) * 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 = (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701 : Int) * 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH2)) = q11EdgeS002G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 1 4 q11EdgeS002G010082P05LogH2 q11EdgeS002G010082P05LogH1 q11EdgeS002G010082P05LogH2_exact hBridge32
theorem q11EdgeS002G010082P05LogH0_exact : hsum (q11EdgeS002G010082P05LogY ^ 2) 0 6 = q11EdgeS002G010082P05LogH0 := by
  have hBridge1 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt2 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge6 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge8 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P05LogH0 = N3.frac (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756) (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P05LogH1 = N3.frac (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701) (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095) := rfl
  have hInt19 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130737765838868845801 : Int) * (39953303706086738787366634924924393070572278116859926640816751624791630084310313774336969701 : Int) * (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) = (5223405664415578891060922390605985343716768814258084909521796341556855839364538135256271010579664012121778075501 : Int) * 22163174631812986705129 * 119435401180394437850827561601675929260491952643852837761521318769845286409746963325421926095 := rfl
  have hBridge23 : ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH1) = N3.frac (5223405664415578891060922390605985343716768814258084909521796341556855839364538135256271010579664012121778075501) (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 + (5223405664415578891060922390605985343716768814258084909521796341556855839364538135256271010579664012121778075501 : Int) * 1) * (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) = (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756 : Int) * 1 * 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH1)) = N3.frac (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756) (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756 : Int) * 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 = (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756 : Int) * 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P05LogY ^ 2) * q11EdgeS002G010082P05LogH1)) = q11EdgeS002G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 0 5 q11EdgeS002G010082P05LogH1 q11EdgeS002G010082P05LogH0 q11EdgeS002G010082P05LogH1_exact hBridge32
theorem q11EdgeS002G010082P05LogP0_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P05LogP0 := by
  have hBridge1 : q11EdgeS002G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P05LogP1_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P05LogP1 := by
  have hBridge1 : q11EdgeS002G010082P05LogP1 = N3.frac (130737765838868845801) (22163174631812986705129) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130737765838868845801 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 1 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP0 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130737765838868845801 : Int) * 22163174631812986705129 = (130737765838868845801 : Int) * 22163174631812986705129 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP0 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 0 q11EdgeS002G010082P05LogP0 q11EdgeS002G010082P05LogP1 q11EdgeS002G010082P05LogP0_exact hBridge19
theorem q11EdgeS002G010082P05LogP2_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P05LogP2 := by
  have hBridge1 : q11EdgeS002G010082P05LogP2 = N3.frac (17092363416538901760005689985501915331601) (491206309760238718798571608147514507594906641) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP1 = N3.frac (130737765838868845801) (22163174631812986705129) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (491206309760238718798571608147514507594906641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130737765838868845801 : Int) * (130737765838868845801 : Int) * (491206309760238718798571608147514507594906641 : Int) = (17092363416538901760005689985501915331601 : Int) * 22163174631812986705129 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP1 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (17092363416538901760005689985501915331601) (491206309760238718798571608147514507594906641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491206309760238718798571608147514507594906641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491206309760238718798571608147514507594906641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17092363416538901760005689985501915331601 : Int) * 491206309760238718798571608147514507594906641 = (17092363416538901760005689985501915331601 : Int) * 491206309760238718798571608147514507594906641 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP1 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 1 q11EdgeS002G010082P05LogP1 q11EdgeS002G010082P05LogP2 q11EdgeS002G010082P05LogP1_exact hBridge19
theorem q11EdgeS002G010082P05LogP3_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P05LogP3 := by
  have hBridge1 : q11EdgeS002G010082P05LogP3 = N3.frac (2234617405984311222900935809619503475003364749659957051457401) (10886691223464594664290996494700409525571306401544934467328950861689) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP2 = N3.frac (17092363416538901760005689985501915331601) (491206309760238718798571608147514507594906641) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (491206309760238718798571608147514507594906641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10886691223464594664290996494700409525571306401544934467328950861689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17092363416538901760005689985501915331601 : Int) * (130737765838868845801 : Int) * (10886691223464594664290996494700409525571306401544934467328950861689 : Int) = (2234617405984311222900935809619503475003364749659957051457401 : Int) * 491206309760238718798571608147514507594906641 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP2 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (2234617405984311222900935809619503475003364749659957051457401) (10886691223464594664290996494700409525571306401544934467328950861689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10886691223464594664290996494700409525571306401544934467328950861689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10886691223464594664290996494700409525571306401544934467328950861689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234617405984311222900935809619503475003364749659957051457401 : Int) * 10886691223464594664290996494700409525571306401544934467328950861689 = (2234617405984311222900935809619503475003364749659957051457401 : Int) * 10886691223464594664290996494700409525571306401544934467328950861689 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP2 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 2 q11EdgeS002G010082P05LogP2 q11EdgeS002G010082P05LogP3 q11EdgeS002G010082P05LogP2_exact hBridge19
theorem q11EdgeS002G010082P05LogP4_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P05LogP4 := by
  have hBridge1 : q11EdgeS002G010082P05LogP4 = N3.frac (292148887163037398511368950026998246309975627905108537042188078432066141789223201) (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP3 = N3.frac (2234617405984311222900935809619503475003364749659957051457401) (10886691223464594664290996494700409525571306401544934467328950861689) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (10886691223464594664290996494700409525571306401544934467328950861689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234617405984311222900935809619503475003364749659957051457401 : Int) * (130737765838868845801 : Int) * (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 : Int) = (292148887163037398511368950026998246309975627905108537042188078432066141789223201 : Int) * 10886691223464594664290996494700409525571306401544934467328950861689 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP3 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (292148887163037398511368950026998246309975627905108537042188078432066141789223201) (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292148887163037398511368950026998246309975627905108537042188078432066141789223201 : Int) * 241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 = (292148887163037398511368950026998246309975627905108537042188078432066141789223201 : Int) * 241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP3 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 3 q11EdgeS002G010082P05LogP3 q11EdgeS002G010082P05LogP4 q11EdgeS002G010082P05LogP3_exact hBridge19
theorem q11EdgeS002G010082P05LogP5_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P05LogP5 := by
  have hBridge1 : q11EdgeS002G010082P05LogP5 = N3.frac (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001) (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP4 = N3.frac (292148887163037398511368950026998246309975627905108537042188078432066141789223201) (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292148887163037398511368950026998246309975627905108537042188078432066141789223201 : Int) * (130737765838868845801 : Int) * (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 : Int) = (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001 : Int) * 241283638748271591617833457781163493455539298270409773255598623777465225070195885505902881 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP4 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001) (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001 : Int) * 5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 = (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001 : Int) * 5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP4 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 4 q11EdgeS002G010082P05LogP4 q11EdgeS002G010082P05LogP5 q11EdgeS002G010082P05LogP4_exact hBridge19
theorem q11EdgeS002G010082P05LogP6_exact : (q11EdgeS002G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P05LogP6 := by
  have hBridge1 : q11EdgeS002G010082P05LogP6 = N3.frac (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801) (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721) := rfl
  have hBridge2 : q11EdgeS002G010082P05LogP5 = N3.frac (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001) (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649) := rfl
  have hBridge3 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hInt4 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge8 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge10 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge9.trans hBridge8
  have hInt11 : (5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38194892800007299869294471415556187067102977467485884468514026104064999507565528535302644643240629001 : Int) * (130737765838868845801 : Int) * (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 : Int) = (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801 : Int) * 5347611421377221924909851973791507365216108337514766113347582907258979774457818972894202293625068421504458576649 * 22163174631812986705129 := rfl
  have hBridge15 : (q11EdgeS002G010082P05LogP5 * (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801) (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801 : Int) * 118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 = (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801 : Int) * 118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 := rfl
  have hBridge19 : (q11EdgeS002G010082P05LogP5 * (q11EdgeS002G010082P05LogY ^ 2)) = q11EdgeS002G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05LogY ^ 2) 5 q11EdgeS002G010082P05LogP5 q11EdgeS002G010082P05LogP6 q11EdgeS002G010082P05LogP5_exact hBridge19
def q11EdgeS002G010082P05LogPositive : QI := ⟨((232837679219 : Rat) / 274877906944), ((931350716877 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P05LogPositive_exact : logPos q11EdgeS002G010082P05LogArgument q11EdgeS002G010082P05LogK = q11EdgeS002G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P05LogArgument q11EdgeS002G010082P05LogK q11EdgeS002G010082P05LogDown q11EdgeS002G010082P05LogUp q11EdgeS002G010082P05LogY q11EdgeS002G010082P05LogH0 q11EdgeS002G010082P05LogP6 q11EdgeS002G010082P05LogPositive
    q11EdgeS002G010082P05LogDown_exact q11EdgeS002G010082P05LogUp_exact q11EdgeS002G010082P05LogY_exact q11EdgeS002G010082P05LogH0_exact q11EdgeS002G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05LogDown = N3.frac (80153538387) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G010082P05LogUp = N3.frac (1282456614193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P05LogY = N3.frac (11434061651) (148873015123) := rfl
  have hBridge7 : q11EdgeS002G010082P05LogH0 = N3.frac (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756) (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255) := rfl
  have hBridge8 : q11EdgeS002G010082P05LogP6 = N3.frac (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801) (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (80153538387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80153538386 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148873015123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148873015122 rfl
  have hInt15 : (0 : Int) * 148873015123 ≤ (11434061651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11434061651 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11434061651 : Int) * (2652291059246140431721437649417402131125690395884067311016575335434751844195984929717886406354988532656828773516756 : Int) * (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) = (30326459487816463280106674141791100199549930016477022282797313868246957474422838213061215207677777073796207022541304185524156 : Int) * 148873015123 * 2647067653581724852830376727026796145781973627069809226107053539093194988356620391582630135344408868644706995441255 := rfl
  have hBridge21 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0) = N3.frac (30326459487816463280106674141791100199549930016477022282797313868246957474422838213061215207677777073796207022541304185524156) (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (30326459487816463280106674141791100199549930016477022282797313868246957474422838213061215207677777073796207022541304185524156 : Int) * (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) = (60652918975632926560213348283582200399099860032954044565594627736493914948845676426122430415355554147592414045082608371048312 : Int) * 1 * 394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) = N3.frac (60652918975632926560213348283582200399099860032954044565594627736493914948845676426122430415355554147592414045082608371048312) (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17644436570026773730054288348348393995203010485979078325394488678136075380982008482083764565459998979142493431467668874644512540027430172199539683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11434061651 : Int) * (4993514951128052007231400085455753525632953580389582749422130553359108853841808642942319649030361786883044631378117674801 : Int) * (17644436570026773730054288348348393995203010485979078325394488678136075380982008482083764565459998979142493431467668874644512540027430172199539683 : Int) = (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 148873015123 * 118520045795061033037194694315645092526531178973004229891595655542206959060314271983173774720217929948927870156653580538931935607932721 := rfl
  have hBridge31 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) = N3.frac (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451) (17644436570026773730054288348348393995203010485979078325394488678136075380982008482083764565459998979142493431467668874644512540027430172199539683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148873015123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11434061651 : Int) * (11434061651 : Int) * (22163174631812986705129 : Int) = (130737765838868845801 : Int) * 148873015123 * 148873015123 := rfl
  have hBridge36 : (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) = N3.frac (130737765838868845801) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G010082P05LogY ^ 2) = (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogY) := pow_two q11EdgeS002G010082P05LogY
  have hBridge38 : (q11EdgeS002G010082P05LogY ^ 2) = N3.frac (130737765838868845801) (22163174631812986705129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 22163174631812986705129 - (130737765838868845801 : Int) * 1) * (22163174631812986705129 : Int) = (22032436865974117859328 : Int) * 1 * 22163174631812986705129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2)) = N3.frac (22032436865974117859328) (22163174631812986705129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17644436570026773730054288348348393995203010485979078325394488678136075380982008482083764565459998979142493431467668874644512540027430172199539683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22163174631812986705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17540354268868537776575442728831318483210304380637396500317792524225858106354283746847711158720350432776758652179775064861660353467615758312800256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22032436865974117859328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 22163174631812986705129 * (17540354268868537776575442728831318483210304380637396500317792524225858106354283746847711158720350432776758652179775064861660353467615758312800256 : Int) = (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 17644436570026773730054288348348393995203010485979078325394488678136075380982008482083764565459998979142493431467668874644512540027430172199539683 * (22032436865974117859328 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))) = N3.frac (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451) (17540354268868537776575442728831318483210304380637396500317792524225858106354283746847711158720350432776758652179775064861660353467615758312800256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17540354268868537776575442728831318483210304380637396500317792524225858106354283746847711158720350432776758652179775064861660353467615758312800256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * (8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 : Int) = (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 1 * 17540354268868537776575442728831318483210304380637396500317792524225858106354283746847711158720350432776758652179775064861660353467615758312800256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2)))) = N3.frac (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451) (8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G010082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G010082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G010082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1282456614193 : Int) * 68719476736 - (80153538387 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282456614192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (80153538387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1282456614192 : Int) = (1 : Int) * 1099511627776 * (80153538387 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) / q11EdgeS002G010082P05LogDown) = N3.frac (1) (1282456614192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((60652918975632926560213348283582200399099860032954044565594627736493914948845676426122430415355554147592414045082608371048312 : Int) * 8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 - (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365) * (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) = (222721934677936582375232011581394675285130619811664928154871760416483179979849234495501576519196168180359103714469685346067132568204981247930494641 : Int) * 394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 * 8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) = N3.frac (222721934677936582375232011581394675285130619811664928154871760416483179979849234495501576519196168180359103714469685346067132568204981247930494641) (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G010082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((222721934677936582375232011581394675285130619811664928154871760416483179979849234495501576519196168180359103714469685346067132568204981247930494641 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) * (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Int) = (116897661308838356009608040139779571479338801448894221787198437045823357248566814782541662724401291704661212716316791424472136936207544507541831638170322323842529 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogK : Rat) * L2.lo)) = N3.frac (116897661308838356009608040139779571479338801448894221787198437045823357248566814782541662724401291704661212716316791424472136936207544507541831638170322323842529) (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((60652918975632926560213348283582200399099860032954044565594627736493914948845676426122430415355554147592414045082608371048312 : Int) * 8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 + (57096157806388398646218126400147754244747800035395673755058725370878795777247188224747128903961839042055255441761966586007403156451 : Int) * 394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365) * (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) = (222721934677955424107308119752947927266842668570565694928883440988822349359221624498108068091310334732897411121353563580362914017178363690972123471 : Int) * 394076942823276249131841623836447465437237872443550871094960307942391889208002956473251078043243718315238785046229847673099365 * 8770177134434268888287721364415659241605152190318698250158896262112929053177141873423855579360175216388379326089887532430830176733807879156400128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) = N3.frac (222721934677955424107308119752947927266842668570565694928883440988822349359221624498108068091310334732897411121353563580362914017178363690972123471) (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282456614192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((222721934677955424107308119752947927266842668570565694928883440988822349359221624498108068091310334732897411121353563580362914017178363690972123471 : Int) * 1282456614192 + (1 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) * (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) = (222721934679083789161663875351344466044595385848482379597361888053799126847908732642217420117659617985559061417301154780499134713081712672061034831 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 * 1282456614192 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) / q11EdgeS002G010082P05LogDown)) = N3.frac (222721934679083789161663875351344466044595385848482379597361888053799126847908732642217420117659617985559061417301154780499134713081712672061034831) (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G010082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((222721934679083789161663875351344466044595385848482379597361888053799126847908732642217420117659617985559061417301154780499134713081712672061034831 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120) * (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Int) = (116897661308947762174528746220896385627863299440641699816197286699898839815336959820189336988568855926454854176108537406178382810009878612745615357153121691752991 : Int) * 1447079227181654366567474025128583774864850111402585211276217883248633293774228409114936170594428910704082588804831442851086979161078300060806021120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) / q11EdgeS002G010082P05LogDown)) + ((q11EdgeS002G010082P05LogK : Rat) * L2.hi)) = N3.frac (116897661308947762174528746220896385627863299440641699816197286699898839815336959820189336988568855926454854176108537406178382810009878612745615357153121691752991) (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931350716876 : Int) * 138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 ≤ (116897661308838356009608040139779571479338801448894221787198437045823357248566814782541662724401291704661212716316791424472136936207544507541831638170322323842529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6992561720119889152075007101642631454928991655466632267074585098608081571328257946606298817504461763813892150669976043747121713265373165475752622690075886485504 rfl
  have hInt114 : (116897661308838356009608040139779571479338801448894221787198437045823357248566814782541662724401291704661212716316791424472136936207544507541831638170322323842529 : Int) * 1099511627776 < ((931350716876 : Int)+1) * 138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131011667556694988030644607416387895170213116441856328708211696796899091373143903262017222090319950649218886475279067502079502123354795526236247377309924113514495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogK : Rat) * L2.lo))) = N3.frac (931350716876) 1099511627776 := root129_rdn_cert (931350716876 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931350716877 : Int)-1) * 138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 < (116897661308947762174528746220896385627863299440641699816197286699898839815336959820189336988568855926454854176108537406178382810009878612745615357153121691752991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127285912200814942368085227549080846974441574062787947051102934460760858754931390122107865942849877585957370465611494614234968194078042218500436579146049326678015 rfl
  have hInt118 : (116897661308947762174528746220896385627863299440641699816197286699898839815336959820189336988568855926454854176108537406178382810009878612745615357153121691752991 : Int) * 1099511627776 ≤ (931350716877 : Int) * 138004229276814877182719614518030526625142108097322960975286281895507172944472161208623520907824412413032778625949043545826623836620168691712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10718317075999934814634386968949679650700534034535013924183347434746314189540771086515654964974534827075408160337548931591655642542126473211563420853950673321984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) / q11EdgeS002G010082P05LogDown)) + ((q11EdgeS002G010082P05LogK : Rat) * L2.hi))) = N3.frac (931350716877) 1099511627776 := root129_rup_cert (931350716877 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G010082P05LogPositive.lo = N3.frac (232837679219) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G010082P05LogPositive.hi = N3.frac (931350716877) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931350716876 : Int) * 274877906944 = (232837679219 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogK : Rat) * L2.lo))) = q11EdgeS002G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931350716877 : Int) * 1099511627776 = (931350716877 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P05LogY * q11EdgeS002G010082P05LogP6) / ((1 : Rat) - (q11EdgeS002G010082P05LogY ^ 2))))) + ((q11EdgeS002G010082P05LogUp - q11EdgeS002G010082P05LogDown) / q11EdgeS002G010082P05LogDown)) + ((q11EdgeS002G010082P05LogK : Rat) * L2.hi))) = q11EdgeS002G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G010082P05LogValue : QI := ⟨((232837679219 : Rat) / 274877906944), ((931350716877 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P05LogValue_exact : logI q11EdgeS002G010082P05LogArgument = q11EdgeS002G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P05LogArgument q11EdgeS002G010082P05LogK q11EdgeS002G010082P05LogPositive q11EdgeS002G010082P05LogValue q11EdgeS002G010082P05LogK_exact q11EdgeS002G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05LogArgument = N3.frac (37686096724438283293583237602001906329) (16155050040471477691865380246506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt7 : (0 : Int) * 16155050040471477691865380246506250000 < (37686096724438283293583237602001906329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37686096724438283293583237602001906328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P05LogPositive.lo = N3.frac (232837679219) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G010082P05LogPositive.hi = N3.frac (931350716877) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082P05LogValue.lo = N3.frac (232837679219) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G010082P05LogValue.hi = N3.frac (931350716877) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232837679219 : Int) * 274877906944 = (232837679219 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G010082P05LogPositive.lo = q11EdgeS002G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (931350716877 : Int) * 1099511627776 = (931350716877 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082P05LogPositive.hi = q11EdgeS002G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P05AtanMagnitude : Rat := ((24719749971057059 : Rat) / 2578311000000000)
def q11EdgeS002G010082P05AtanReduced : Rat := ((2578311000000000 : Rat) / 24719749971057059)
def q11EdgeS002G010082P05AtanRatio : Rat := ((2578311000000000 : Rat) / 24719749971057059)
def q11EdgeS002G010082P05AtanDown : Rat := ((114680889889 : Rat) / 1099511627776)
def q11EdgeS002G010082P05AtanUp : Rat := ((57340444945 : Rat) / 549755813888)
def q11EdgeS002G010082P05AtanIndex : Nat := 0
theorem q11EdgeS002G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P05AtanArgument = q11EdgeS002G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P05AtanArgument = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2578311000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2578310999999999 rfl
  have hInt5 : (0 : Int) * 2578311000000000 ≤ (24719749971057059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24719749971057059 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P05AtanMagnitude = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hInt8 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24719749971057059 : Int) * 2578311000000000 = (24719749971057059 : Int) * 2578311000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P05AtanArgument = q11EdgeS002G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P05AtanMagnitude = q11EdgeS002G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P05AtanMagnitude = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2578311000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2578310999999999 rfl
  have hInt5 : (1 : Int) * 2578311000000000 < (24719749971057059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22141438971057058 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2578311000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2578311000000000 * (24719749971057059 : Int) = (2578311000000000 : Int) * 1 * (24719749971057059 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P05AtanMagnitude) = N3.frac (2578311000000000) (24719749971057059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P05AtanReduced = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hInt14 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2578311000000000 : Int) * 24719749971057059 = (2578311000000000 : Int) * 24719749971057059 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P05AtanMagnitude) = q11EdgeS002G010082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P05AtanIndex_exact : atIdx q11EdgeS002G010082P05AtanReduced = q11EdgeS002G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P05AtanReduced = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24719749971057059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24719749971057058 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2578311000000000 : Int) * 8 < (1 : Int) * 24719749971057059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4093261971057058 rfl
  have hBridge13 : q11EdgeS002G010082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P05AtanIndex]
theorem q11EdgeS002G010082P05AtanRatio_exact : (q11EdgeS002G010082P05AtanReduced - (q11EdgeS002G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P05AtanReduced * ((q11EdgeS002G010082P05AtanIndex : Rat) / 4)) = q11EdgeS002G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P05AtanReduced = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2578311000000000 : Int) * 1 - (0 : Int) * 24719749971057059) * (24719749971057059 : Int) = (2578311000000000 : Int) * 24719749971057059 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P05AtanReduced - ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2578311000000000) (24719749971057059) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2578311000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24719749971057059 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P05AtanReduced * ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P05AtanReduced * ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2578311000000000 : Int) * 1 * (24719749971057059 : Int) = (2578311000000000 : Int) * 24719749971057059 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P05AtanReduced - ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P05AtanReduced * ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2578311000000000) (24719749971057059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P05AtanRatio = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hInt35 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24719749971057059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2578311000000000 : Int) * 24719749971057059 = (2578311000000000 : Int) * 24719749971057059 := rfl
  have hBridge38 : ((q11EdgeS002G010082P05AtanReduced - ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P05AtanReduced * ((q11EdgeS002G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P05AtanDown_exact : rdn q11EdgeS002G010082P05AtanRatio = q11EdgeS002G010082P05AtanDown := by
  have hBridge1 : q11EdgeS002G010082P05AtanRatio = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hInt2 : 0 < (24719749971057059 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114680889889 : Int) * 24719749971057059 ≤ (2578311000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8360815884823549 rfl
  have hInt4 : (2578311000000000 : Int) * 1099511627776 < ((114680889889 : Int)+1) * 24719749971057059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16358934086233509 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P05AtanRatio) = N3.frac (114680889889) 1099511627776 := root129_rdn_cert (114680889889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114680889889 : Int) * 1099511627776 = (114680889889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P05AtanRatio) = q11EdgeS002G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P05AtanUp_exact : rup q11EdgeS002G010082P05AtanRatio = q11EdgeS002G010082P05AtanUp := by
  have hBridge1 : q11EdgeS002G010082P05AtanRatio = N3.frac (2578311000000000) (24719749971057059) := rfl
  have hInt2 : 0 < (24719749971057059 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114680889890 : Int)-1) * 24719749971057059 < (2578311000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8360815884823548 rfl
  have hInt4 : (2578311000000000 : Int) * 1099511627776 ≤ (114680889890 : Int) * 24719749971057059 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16358934086233510 rfl
  have hBridge5 : (rup q11EdgeS002G010082P05AtanRatio) = N3.frac (114680889890) 1099511627776 := root129_rup_cert (114680889890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P05AtanUp = N3.frac (57340444945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114680889890 : Int) * 549755813888 = (57340444945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P05AtanRatio) = q11EdgeS002G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P05AtanH0 : Rat := ((8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G010082P05AtanH1 : Rat := ((2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G010082P05AtanH2 : Rat := ((1214990290554888954108217254856408237691559252908045574868819025536890370693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G010082P05AtanH3 : Rat := ((143475302348310586902077540467262350804656809902015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G010082P05AtanH4 : Rat := ((13179818657209324439877047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P05AtanP1 : Rat := ((13151706505732942432321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G010082P05AtanP2 : Rat := ((172967384012938202535430440505306623665447041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G010082P05AtanP3 : Rat := ((2274816269602567497598871393268836725725110709909966639794352212161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G010082P05AtanP4 : Rat := ((29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G010082P05AtanP5 : Rat := ((393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G010082P05AtanP6 : Rat := ((5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G010082P05AtanH6_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 6 0 = q11EdgeS002G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P05AtanH5_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 5 1 = q11EdgeS002G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13151706505732942432321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH6)) = q11EdgeS002G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 5 0 q11EdgeS002G010082P05AtanH6 q11EdgeS002G010082P05AtanH5 q11EdgeS002G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cda12be9040b57ed : q11EdgeS002G010082P05AtanH4 = N3.frac (13179818657209324439877047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanH4_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 4 2 = q11EdgeS002G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH4 = N3.frac (13179818657209324439877047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda12be9040b57ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13151706505732942432321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13151706505732942432321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH5) = N3.frac (-13151706505732942432321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13151706505732942432321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13179818657209324439877047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH5)) = N3.frac (13179818657209324439877047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13179818657209324439877047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13179818657209324439877047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH5)) = q11EdgeS002G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 4 1 q11EdgeS002G010082P05AtanH5 q11EdgeS002G010082P05AtanH4 q11EdgeS002G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c8be2258c22e9d2 : q11EdgeS002G010082P05AtanH3 = N3.frac (143475302348310586902077540467262350804656809902015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanH3_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 3 3 = q11EdgeS002G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH3 = N3.frac (143475302348310586902077540467262350804656809902015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c8be2258c22e9d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH4 = N3.frac (13179818657209324439877047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda12be9040b57ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13151706505732942432321 : Int) * (13179818657209324439877047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-173337106778400285726751138807095448754358836087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH4) = N3.frac (-173337106778400285726751138807095448754358836087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-173337106778400285726751138807095448754358836087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143475302348310586902077540467262350804656809902015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH4)) = N3.frac (143475302348310586902077540467262350804656809902015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143475302348310586902077540467262350804656809902015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143475302348310586902077540467262350804656809902015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH4)) = q11EdgeS002G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 3 2 q11EdgeS002G010082P05AtanH4 q11EdgeS002G010082P05AtanH3 q11EdgeS002G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7e882f7b309baf3 : q11EdgeS002G010082P05AtanH2 = N3.frac (1214990290554888954108217254856408237691559252908045574868819025536890370693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanH2_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 2 4 = q11EdgeS002G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH2 = N3.frac (1214990290554888954108217254856408237691559252908045574868819025536890370693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7e882f7b309baf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH3 = N3.frac (143475302348310586902077540467262350804656809902015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c8be2258c22e9d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13151706505732942432321 : Int) * (143475302348310586902077540467262350804656809902015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1886945067306277258601582631686858755377417525351672621890814391779026815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH3) = N3.frac (-1886945067306277258601582631686858755377417525351672621890814391779026815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1886945067306277258601582631686858755377417525351672621890814391779026815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214990290554888954108217254856408237691559252908045574868819025536890370693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH3)) = N3.frac (1214990290554888954108217254856408237691559252908045574868819025536890370693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214990290554888954108217254856408237691559252908045574868819025536890370693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214990290554888954108217254856408237691559252908045574868819025536890370693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH3)) = q11EdgeS002G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 2 3 q11EdgeS002G010082P05AtanH3 q11EdgeS002G010082P05AtanH2 q11EdgeS002G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4dbffb822e5e55f8 : q11EdgeS002G010082P05AtanH1 = N3.frac (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanH1_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 1 5 = q11EdgeS002G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH1 = N3.frac (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dbffb822e5e55f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH2 = N3.frac (1214990290554888954108217254856408237691559252908045574868819025536890370693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7e882f7b309baf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13151706505732942432321 : Int) * (1214990290554888954108217254856408237691559252908045574868819025536890370693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15979195708693091056103386167430399560811223413391075702836228216015955132792758899175450754368453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH2) = N3.frac (-15979195708693091056103386167430399560811223413391075702836228216015955132792758899175450754368453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15979195708693091056103386167430399560811223413391075702836228216015955132792758899175450754368453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH2)) = N3.frac (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH2)) = q11EdgeS002G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 1 4 q11EdgeS002G010082P05AtanH2 q11EdgeS002G010082P05AtanH1 q11EdgeS002G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36d909bab97b37d4 : q11EdgeS002G010082P05AtanH0 = N3.frac (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanH0_exact : hsum (-q11EdgeS002G010082P05AtanDown ^ 2) 0 6 = q11EdgeS002G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge8 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (-13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P05AtanH0 = N3.frac (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36d909bab97b37d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P05AtanH1 = N3.frac (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4dbffb822e5e55f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13151706505732942432321 : Int) * (2451085830779958054110146684458402292805312499908542873585996828818647828143847076377345759657376827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32235961466778608374506959601213596878347578168639244197805819674296613445983288078279225336750365849197452882171841225467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH1) = N3.frac (-32235961466778608374506959601213596878347578168639244197805819674296613445983288078279225336750365849197452882171841225467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32235961466778608374506959601213596878347578168639244197805819674296613445983288078279225336750365849197452882171841225467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH1)) = N3.frac (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P05AtanDown ^ 2)) * q11EdgeS002G010082P05AtanH1)) = q11EdgeS002G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P05AtanDown ^ 2) 0 5 q11EdgeS002G010082P05AtanH1 q11EdgeS002G010082P05AtanH0 q11EdgeS002G010082P05AtanH1_exact hBridge33
theorem q11EdgeS002G010082P05AtanP0_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c92383c68b3bcf78 : q11EdgeS002G010082P05AtanP1 = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP1_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP1 = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c92383c68b3bcf78
  have hBridge2 : q11EdgeS002G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP0 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13151706505732942432321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13151706505732942432321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP0 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 0 q11EdgeS002G010082P05AtanP0 q11EdgeS002G010082P05AtanP1 q11EdgeS002G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9ecc8c03b29f644 : q11EdgeS002G010082P05AtanP2 = N3.frac (172967384012938202535430440505306623665447041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP2_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP2 = N3.frac (172967384012938202535430440505306623665447041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9ecc8c03b29f644
  have hBridge2 : q11EdgeS002G010082P05AtanP1 = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c92383c68b3bcf78
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13151706505732942432321 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (172967384012938202535430440505306623665447041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP1 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (172967384012938202535430440505306623665447041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172967384012938202535430440505306623665447041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (172967384012938202535430440505306623665447041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP1 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 1 q11EdgeS002G010082P05AtanP1 q11EdgeS002G010082P05AtanP2 q11EdgeS002G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbd7de0b1152644b : q11EdgeS002G010082P05AtanP3 = N3.frac (2274816269602567497598871393268836725725110709909966639794352212161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP3_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP3 = N3.frac (2274816269602567497598871393268836725725110709909966639794352212161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd7de0b1152644b
  have hBridge2 : q11EdgeS002G010082P05AtanP2 = N3.frac (172967384012938202535430440505306623665447041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9ecc8c03b29f644
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172967384012938202535430440505306623665447041 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2274816269602567497598871393268836725725110709909966639794352212161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP2 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (2274816269602567497598871393268836725725110709909966639794352212161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2274816269602567497598871393268836725725110709909966639794352212161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2274816269602567497598871393268836725725110709909966639794352212161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP2 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 2 q11EdgeS002G010082P05AtanP2 q11EdgeS002G010082P05AtanP3 q11EdgeS002G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac5d6158ccffa8f9 : q11EdgeS002G010082P05AtanP4 = N3.frac (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP4_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP4 = N3.frac (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac5d6158ccffa8f9
  have hBridge2 : q11EdgeS002G010082P05AtanP3 = N3.frac (2274816269602567497598871393268836725725110709909966639794352212161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd7de0b1152644b
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2274816269602567497598871393268836725725110709909966639794352212161 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP3 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP3 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 3 q11EdgeS002G010082P05AtanP3 q11EdgeS002G010082P05AtanP4 q11EdgeS002G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f53beaf350a027fd : q11EdgeS002G010082P05AtanP5 = N3.frac (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP5_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP5 = N3.frac (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f53beaf350a027fd
  have hBridge2 : q11EdgeS002G010082P05AtanP4 = N3.frac (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac5d6158ccffa8f9
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29917715932279230092598538301188868305668766702171252417064791838829803588924850375655681 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP4 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP4 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 4 q11EdgeS002G010082P05AtanP4 q11EdgeS002G010082P05AtanP5 q11EdgeS002G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_524fe03be454d05c : q11EdgeS002G010082P05AtanP6 = N3.frac (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanP6_exact : (q11EdgeS002G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P05AtanP6 = N3.frac (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_524fe03be454d05c
  have hBridge2 : q11EdgeS002G010082P05AtanP5 = N3.frac (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f53beaf350a027fd
  have hBridge3 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114680889889 : Int) * (114680889889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13151706505732942432321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P05AtanDown ^ 2) = (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanDown) := pow_two q11EdgeS002G010082P05AtanDown
  have hBridge10 : (q11EdgeS002G010082P05AtanDown ^ 2) = N3.frac (13151706505732942432321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393469019263226853370113421550655679251094895834239270016757687371655158306138767098475788499518970397341665601 : Int) * (13151706505732942432321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P05AtanP5 * (q11EdgeS002G010082P05AtanDown ^ 2)) = N3.frac (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P05AtanP5 * (q11EdgeS002G010082P05AtanDown ^ 2)) = q11EdgeS002G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P05AtanDown ^ 2) 5 q11EdgeS002G010082P05AtanP5 q11EdgeS002G010082P05AtanP6 q11EdgeS002G010082P05AtanP5_exact hBridge19
def q11EdgeS002G010082P05AtanSeries : QI := ⟨((16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Rat) / (45045 * 2 ^ 520)), ((16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G010082P05AtanShifted : QI := ⟨((16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Rat) / (45045 * 2 ^ 520)), ((16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G010082P05AtanPositive : QI := ⟨((4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G010082P05AtanValue : QI := ⟨((806420553809 : Rat) / 549755813888), ((403210276905 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9cb17de369a822ee : q11EdgeS002G010082P05AtanSeries.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf0a90d95a792941 : q11EdgeS002G010082P05AtanSeries.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanSeries_exact : atser q11EdgeS002G010082P05AtanRatio = q11EdgeS002G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P05AtanRatio q11EdgeS002G010082P05AtanDown q11EdgeS002G010082P05AtanUp q11EdgeS002G010082P05AtanH0 q11EdgeS002G010082P05AtanP6 q11EdgeS002G010082P05AtanSeries
    q11EdgeS002G010082P05AtanDown_exact q11EdgeS002G010082P05AtanUp_exact q11EdgeS002G010082P05AtanH0_exact q11EdgeS002G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05AtanDown = N3.frac (114680889889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P05AtanUp = N3.frac (57340444945) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082P05AtanH0 = N3.frac (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36d909bab97b37d4
  have hBridge7 : q11EdgeS002G010082P05AtanP6 = N3.frac (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_524fe03be454d05c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114680889889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114680889889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114680889889 : Int) * (8915259866104359654783252971389222547674082993984620227760428850739047396842371451313441923778927220076207038003398223322373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1022409935036534952953052286173119498351127564892197681699275842103023510790032086697713957686487483304104369514034550056651289763186597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) = N3.frac (1022409935036534952953052286173119498351127564892197681699275842103023510790032086697713957686487483304104369514034550056651289763186597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114680889889 : Int) * (5174789060448541054780149752055859631060803462978131913860978997013331363923905841922251657497036804500186611293715630723074356289921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) = N3.frac (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat)) = N3.frac (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1022409935036534952953052286173119498351127564892197681699275842103023510790032086697713957686487483304104369514034550056651289763186597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) - ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat))) = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1022409935036534952953052286173119498351127564892197681699275842103023510790032086697713957686487483304104369514034550056651289763186597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (593449414440100901653938270818448689726924166201665034028407765210227514011227632832289582432365419120666320449726646084631075705243984761508769 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16068230993052432539770379047696127572143083680900665786589540790287063799882533390512345091428313033870250618769074942181789416206863265543783523390454800084521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) + ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat))) = N3.frac (16068230993052432539770379047696127572143083680900665786589540790287063799882533390512345091428313033870250618769074942181789416206863265543783523390454800084521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57340444945 : Int) * 1099511627776 - (114680889889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G010082P05AtanUp - q11EdgeS002G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16068230993052432539770379047696127572143083680900665786589540790287063799882533390512345091428313033870250618769074942181789416206863265543783523390454800084521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) + ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P05AtanUp - q11EdgeS002G010082P05AtanDown)) = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P05AtanSeries.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb17de369a822ee
  have hBridge52 : q11EdgeS002G010082P05AtanSeries.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf0a90d95a792941
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) - ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat))) = q11EdgeS002G010082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanH0) + ((q11EdgeS002G010082P05AtanDown * q11EdgeS002G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P05AtanUp - q11EdgeS002G010082P05AtanDown)) = q11EdgeS002G010082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_649dae3af6f5266d : q11EdgeS002G010082P05AtanShifted.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93b182d98f01b8dc : q11EdgeS002G010082P05AtanShifted.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanShifted_exact : atanS q11EdgeS002G010082P05AtanReduced = q11EdgeS002G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P05AtanReduced q11EdgeS002G010082P05AtanRatio q11EdgeS002G010082P05AtanIndex q11EdgeS002G010082P05AtanSeries q11EdgeS002G010082P05AtanShifted
    q11EdgeS002G010082P05AtanIndex_exact q11EdgeS002G010082P05AtanRatio_exact q11EdgeS002G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05AtanSeries.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb17de369a822ee
  have hBridge5 : q11EdgeS002G010082P05AtanSeries.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf0a90d95a792941
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P05AtanSeries.lo) = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P05AtanSeries.hi) = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P05AtanShifted.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_649dae3af6f5266d
  have hBridge17 : q11EdgeS002G010082P05AtanShifted.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93b182d98f01b8dc
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P05AtanSeries.lo) = q11EdgeS002G010082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P05AtanSeries.hi) = q11EdgeS002G010082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fe290bd8967a9341 : q11EdgeS002G010082P05AtanPositive.lo = N3.frac (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8d83ee1d0efc8a7 : q11EdgeS002G010082P05AtanPositive.hi = N3.frac (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P05AtanPositive_exact : atanP q11EdgeS002G010082P05AtanMagnitude = q11EdgeS002G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P05AtanMagnitude q11EdgeS002G010082P05AtanReduced q11EdgeS002G010082P05AtanShifted q11EdgeS002G010082P05AtanPositive
    q11EdgeS002G010082P05AtanReduced_exact q11EdgeS002G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05AtanMagnitude = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2578311000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2578310999999999 rfl
  have hInt7 : (1 : Int) * 2578311000000000 < (24719749971057059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22141438971057058 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P05AtanShifted.lo = N3.frac (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_649dae3af6f5266d
  have hBridge24 : q11EdgeS002G010082P05AtanShifted.hi = N3.frac (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93b182d98f01b8dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16068230993193051703219362917758711619359116857143111389925884415777514525128858260487481433786632222282745614609969346294153177535188719608257064202076641062441 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P05AtanShifted.hi) = N3.frac (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16068230993048319935328309148447665779926311831480858202117763251601246934069626513840247283932785267063994326414568724581072810549496772189146182576057544315351 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P05AtanShifted.lo) = N3.frac (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P05AtanPositive.lo = N3.frac (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe290bd8967a9341
  have hBridge46 : q11EdgeS002G010082P05AtanPositive.hi = N3.frac (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d83ee1d0efc8a7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P05AtanShifted.hi) = q11EdgeS002G010082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P05AtanShifted.lo) = q11EdgeS002G010082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P05AtanValue_exact : atanI q11EdgeS002G010082P05AtanArgument = q11EdgeS002G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P05AtanArgument q11EdgeS002G010082P05AtanMagnitude q11EdgeS002G010082P05AtanPositive q11EdgeS002G010082P05AtanValue
    q11EdgeS002G010082P05AtanMagnitude_exact q11EdgeS002G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05AtanArgument = N3.frac (24719749971057059) (2578311000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2578311000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2578310999999999 rfl
  have hInt7 : (0 : Int) * 2578311000000000 ≤ (24719749971057059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24719749971057059 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P05AtanPositive.lo = N3.frac (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe290bd8967a9341
  have hBridge10 : q11EdgeS002G010082P05AtanPositive.hi = N3.frac (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d83ee1d0efc8a7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1612841107618 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1114899624435319527293826740208163897087050717628870020178082025464154776937995013994387279063427359753702327930461990117780235636990417497525349934430828480112748749737951232 rfl
  have hInt13 : (4325797411526277324394492961913436296546425868337091957735281143073142004500101450736422242514933368157237830741220068301178968825604471151880939175804229653159092558489749307 : Int) * 1099511627776 < ((1612841107618 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1834097974218314683401055857663820179144922101651327048667415168053652160242976292499950747112979695423531485800056877854423590785197733104218320570838009919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P05AtanPositive.lo) = N3.frac (1612841107618) 1099511627776 := root129_rdn_cert (1612841107618 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1612841107620 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1201147206956563010796790670014095638928738098153282643791250922238730380668445531550771440677862336436057653293697293552310696019627810691052945602005952185878453218101428223 rfl
  have hInt17 : (4325797411529037863805353324840157948118867051988039654067981404130302488269988721910753261565421182057010532686131809038816701290438018468333276087952460917243593686894999749 : Int) * 1099511627776 ≤ (1612841107620 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1747850391697071199898091927857888437303234721126914425054246271279076556512525774943566585498544718741176160436821574419893130402560339910690724903262886214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G010082P05AtanPositive.hi) = N3.frac (1612841107620) 1099511627776 := root129_rup_cert (1612841107620 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P05AtanValue.lo = N3.frac (806420553809) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G010082P05AtanValue.hi = N3.frac (403210276905) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612841107618 : Int) * 549755813888 = (806420553809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P05AtanPositive.lo) = q11EdgeS002G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612841107620 : Int) * 274877906944 = (403210276905 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P05AtanPositive.hi) = q11EdgeS002G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P05 : EV := ⟨⟨((-176828863669 : Rat) / 274877906944), ((-353657727337 : Rat) / 549755813888)⟩, ⟨((232837679219 : Rat) / 549755813888), ((931350716877 : Rat) / 2199023255552)⟩, ⟨((806420553809 : Rat) / 549755813888), ((403210276905 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G010082P05AtU_exact : edge q11EdgeS002G010082P05U q11EdgeS002G010082Y = q11EdgeS002G010082P05 := by
  refine q11Edge082_exact q11EdgeS002G010082P05U q11EdgeS002G010082Y q11EdgeS002G010082P05LogArgument q11EdgeS002G010082P05AtanArgument q11EdgeS002G010082P05LogValue q11EdgeS002G010082P05AtanValue q11EdgeS002G010082P05
    q11EdgeS002G010082P05LogArgument_exact q11EdgeS002G010082P05AtanArgument_exact q11EdgeS002G010082P05LogValue_exact q11EdgeS002G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P05U = N3.frac (6105778242851093573) (4019334527066822500) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (4019334527066822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4019334527066822499 rfl
  have hInt18 : (0 : Int) * 4019334527066822500 ≤ (6105778242851093573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6105778242851093573 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P05LogValue.lo = N3.frac (232837679219) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G010082P05LogValue.hi = N3.frac (931350716877) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232837679219 : Int) * (549755813888 : Int) = (232837679219 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) = N3.frac (232837679219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (931350716877 : Int) * (2199023255552 : Int) = (931350716877 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) = N3.frac (931350716877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P05AtanValue.lo = N3.frac (806420553809) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G010082P05AtanValue.hi = N3.frac (403210276905) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232837679219 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316918134669 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-316918134669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2209652524215760568849530880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6105778242851093573 : Int) * (-316918134669 : Int) * (2209652524215760568849530880000 : Int) = (-1935031851426933059481934382337 : Int) * 4019334527066822500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1935031851426933059481934382337) (2209652524215760568849530880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (806420553809 : Int) * (6905164138174251777654784 : Int) = (1604884803670073874853125 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.lo) = N3.frac (1604884803670073874853125) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2209652524215760568849530880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2209652524215760568849530880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1935031851426933059481934382337 : Int) * 6905164138174251777654784 + (1604884803670073874853125 : Int) * 2209652524215760568849530880000) * (2209652524215760568849530880000 : Int) = (-1421468714252509419528934382337 : Int) * 2209652524215760568849530880000 * 6905164138174251777654784 := rfl
  have hBridge57 : ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.lo)) = N3.frac (-1421468714252509419528934382337) (2209652524215760568849530880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((931350716877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267672538675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1267672538675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (353544403874521691015924940800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6105778242851093573 : Int) * (-1267672538675 : Int) * (353544403874521691015924940800 : Int) = (-309605096228065058387395457431 : Int) * 4019334527066822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-309605096228065058387395457431) (353544403874521691015924940800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (403210276905 : Int) * (3452582069087125888827392 : Int) = (802442401836032004328125 : Int) * 1607733810826729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.hi) = N3.frac (802442401836032004328125) (3452582069087125888827392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (353544403874521691015924940800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (353544403874521691015924940800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-309605096228065058387395457431 : Int) * 3452582069087125888827392 + (802442401836032004328125 : Int) * 353544403874521691015924940800) * (353544403874521691015924940800 : Int) = (-227434994280055381144195457431 : Int) * 353544403874521691015924940800 * 3452582069087125888827392 := rfl
  have hBridge77 : ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.hi)) = N3.frac (-227434994280055381144195457431) (353544403874521691015924940800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2209652524215760568849530880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-707315454676 : Int) * 2209652524215760568849530880000 ≤ (-1421468714252509419528934382337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1207344121926810762454381887488 rfl
  have hInt80 : (-1421468714252509419528934382337 : Int) * 1099511627776 < ((-707315454676 : Int)+1) * 2209652524215760568849530880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002308402288949806395148992511 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.lo))) = N3.frac (-707315454676) 1099511627776 := root129_rdn_cert (-707315454676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (353544403874521691015924940800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-707315454674 : Int)-1) * 353544403874521691015924940800 < (-227434994280055381144195457431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220200195796367393760733036543 rfl
  have hInt84 : (-227434994280055381144195457431 : Int) * 1099511627776 ≤ (-707315454674 : Int) * 353544403874521691015924940800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133344208078154297255191904256 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.hi))) = N3.frac (-707315454674) 1099511627776 := root129_rup_cert (-707315454674 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P05.g.lo = N3.frac (-176828863669) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-707315454676 : Int) * 274877906944 = (-176828863669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.lo))) = q11EdgeS002G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P05.g.hi = N3.frac (-353657727337) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-707315454674 : Int) * 549755813888 = (-353657727337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P05AtanValue.hi))) = q11EdgeS002G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P05.l.lo = N3.frac (232837679219) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232837679219 : Int) * 549755813888 = (232837679219 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.lo) = q11EdgeS002G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P05.l.hi = N3.frac (931350716877) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (931350716877 : Int) * 2199023255552 = (931350716877 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P05LogValue.hi) = q11EdgeS002G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P05.a.lo = N3.frac (806420553809) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (806420553809 : Int) * 549755813888 = (806420553809 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G010082P05AtanValue.lo = q11EdgeS002G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P05.a.hi = N3.frac (403210276905) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (403210276905 : Int) * 274877906944 = (403210276905 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G010082P05AtanValue.hi = q11EdgeS002G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P05_exact : edge (q11EdgeS002G010082X - pinnedEdge 5) q11EdgeS002G010082Y = q11EdgeS002G010082P05 := by
  rw [q11EdgeS002G010082P05U_exact]
  exact q11EdgeS002G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
