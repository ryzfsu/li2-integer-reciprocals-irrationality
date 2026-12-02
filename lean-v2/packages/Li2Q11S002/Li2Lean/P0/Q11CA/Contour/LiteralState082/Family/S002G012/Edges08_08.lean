/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082P08U : Rat := ((1436660607142273015751 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082P08LogArgument : Rat := ((2105375877736535360112971052724884294094001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082P08AtanArgument : Rat := ((1436660607142273015751 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082P08U_exact : q11EdgeS002G012082X - pinnedEdge 8 = q11EdgeS002G012082P08U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (40 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (1436660607142273015751 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 8) = N3.frac (1436660607142273015751) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P08U = N3.frac (1436660607142273015751) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1436660607142273015751 : Int) * 1256312950191206245000 = (1436660607142273015751 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 8) = q11EdgeS002G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P08LogArgument_exact : q11EdgeS002G012082P08U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P08LogArgument := by
  have hBridge1 : q11EdgeS002G012082P08U = N3.frac (1436660607142273015751) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1436660607142273015751 : Int) * (1436660607142273015751 : Int) * (1578322228818132263465305328127000025000000 : Int) = (2063993700114404523357346052724884294094001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082P08U * q11EdgeS002G012082P08U) = N3.frac (2063993700114404523357346052724884294094001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08U ^ 2) = (q11EdgeS002G012082P08U * q11EdgeS002G012082P08U) := pow_two q11EdgeS002G012082P08U
  have hBridge8 : (q11EdgeS002G012082P08U ^ 2) = N3.frac (2063993700114404523357346052724884294094001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2063993700114404523357346052724884294094001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P08U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P08LogArgument = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 = (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P08U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P08AtanArgument_exact : q11EdgeS002G012082P08U / q11EdgeS002G012082Y = q11EdgeS002G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P08U = N3.frac (1436660607142273015751) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1436660607142273015751 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (1436660607142273015751 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P08U / q11EdgeS002G012082Y) = N3.frac (1436660607142273015751) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P08AtanArgument = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1436660607142273015751 : Int) * 203426098675000000000 = (1436660607142273015751 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P08U / q11EdgeS002G012082Y) = q11EdgeS002G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P08LogK : Int := 1
def q11EdgeS002G012082P08LogDown : Rat := ((733337342699 : Rat) / 1099511627776)
def q11EdgeS002G012082P08LogUp : Rat := ((183334335675 : Rat) / 274877906944)
def q11EdgeS002G012082P08LogY : Rat := ((-366174285077 : Rat) / 1832848970475)
theorem q11EdgeS002G012082P08LogK_exact : logRed q11EdgeS002G012082P08LogArgument = q11EdgeS002G012082P08LogK := by
  have hBridge1 : q11EdgeS002G012082P08LogArgument = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (694230675998226007408363215610603016906001 : Int) * 2105375877736535360112971052724884294094001 + (-926057108076004473410393800690366851217619 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P08LogArgument.num = (2105375877736535360112971052724884294094001 : Int) ∧ q11EdgeS002G012082P08LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (694230675998226007408363215610603016906001) (-926057108076004473410393800690366851217619) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2105375877736535360112971052724884294094001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2105375877736535360112971052724884294094001 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2105375877736535360112971052724884294094001 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2105375877736535360112971052724884294094001 : Int) * 1 * (1578322228818132263465305328127000025000000 : Int) = (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P08LogArgument / pow2z (0 : Int)) = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt41 : (4 : Int) * 1578322228818132263465305328127000025000000 < (2105375877736535360112971052724884294094001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2838717937077026477691845666652782282002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2105375877736535360112971052724884294094001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G012082P08LogDown_exact : rdn (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK) = q11EdgeS002G012082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogArgument = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2105375877736535360112971052724884294094001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK) = N3.frac (2105375877736535360112971052724884294094001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3156644457636264526930610656254000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733337342699 : Int) * 3156644457636264526930610656254000050000000 ≤ (2105375877736535360112971052724884294094001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1918445388464804014424928244138607716571776 rfl
  have hInt18 : (2105375877736535360112971052724884294094001 : Int) * 1099511627776 < ((733337342699 : Int)+1) * 3156644457636264526930610656254000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238199069171460512505682412115392333428223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK)) = N3.frac (733337342699) 1099511627776 := root129_rdn_cert (733337342699 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P08LogDown = N3.frac (733337342699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733337342699 : Int) * 1099511627776 = (733337342699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK)) = q11EdgeS002G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P08LogUp_exact : rup (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK) = q11EdgeS002G012082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogArgument = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2105375877736535360112971052724884294094001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (2105375877736535360112971052724884294094001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK) = N3.frac (2105375877736535360112971052724884294094001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3156644457636264526930610656254000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733337342700 : Int)-1) * 3156644457636264526930610656254000050000000 < (2105375877736535360112971052724884294094001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918445388464804014424928244138607716571775 rfl
  have hInt18 : (2105375877736535360112971052724884294094001 : Int) * 1099511627776 ≤ (733337342700 : Int) * 3156644457636264526930610656254000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238199069171460512505682412115392333428224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK)) = N3.frac (733337342700) 1099511627776 := root129_rup_cert (733337342700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P08LogUp = N3.frac (183334335675) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733337342700 : Int) * 274877906944 = (183334335675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P08LogArgument / pow2z q11EdgeS002G012082P08LogK)) = q11EdgeS002G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P08LogY_exact : logCoordinate q11EdgeS002G012082P08LogDown = q11EdgeS002G012082P08LogY := by
  have hBridge1 : q11EdgeS002G012082P08LogDown = N3.frac (733337342699) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733337342699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366174285077 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P08LogDown - (1 : Rat)) = N3.frac (-366174285077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733337342699 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832848970475 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P08LogDown + (1 : Rat)) = N3.frac (1832848970475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366174285077 : Int) * 1099511627776 * (1832848970475 : Int) = (-366174285077 : Int) * 1099511627776 * (1832848970475 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P08LogDown - (1 : Rat)) / (q11EdgeS002G012082P08LogDown + (1 : Rat))) = N3.frac (-366174285077) (1832848970475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P08LogDown = ((q11EdgeS002G012082P08LogDown - (1 : Rat)) / (q11EdgeS002G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P08LogDown = N3.frac (-366174285077) (1832848970475) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt23 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366174285077 : Int) * 1832848970475 = (-366174285077 : Int) * 1832848970475 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P08LogDown = q11EdgeS002G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P08LogH0 : Rat := ((11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556 : Rat) / 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375)
def q11EdgeS002G012082P08LogH1 : Rat := ((1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589 : Rat) / 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375)
def q11EdgeS002G012082P08LogH2 : Rat := ((200333573360213106191231872088124131609057089407310058409305666233732640416 : Rat) / 973037437329728630507068824456439710995176569900659962854539626239990234375)
def q11EdgeS002G012082P08LogH3 : Rat := ((42705339005845518073551873145982433101209406560429 : Rat) / 289651772260117928949846940610691105880488062109375)
def q11EdgeS002G012082P08LogH4 : Rat := ((1413312640657363341594268 : Rat) / 12317562944761313879660625)
def q11EdgeS002G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P08LogP1 : Rat := ((134083607051652064895929 : Rat) / 3359335348571267421725625)
def q11EdgeS002G012082P08LogP2 : Rat := ((17978413679981839343156415679819260897600773041 : Rat) / 11285133984160438790253776906910043086252781640625)
def q11EdgeS002G012082P08LogP3 : Rat := ((2410610555278730903749202654024406094803781611246002059289769613850089 : Rat) / 37910549506353063526249434719082066662149736489636102448878167256103515625)
def q11EdgeS002G012082P08LogP4 : Rat := ((323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681 : Rat) / 127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625)
def q11EdgeS002G012082P08LogP5 : Rat := ((43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649 : Rat) / 427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625)
def q11EdgeS002G012082P08LogP6 : Rat := ((5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921 : Rat) / 1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625)
theorem q11EdgeS002G012082P08LogH6_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 6 0 = q11EdgeS002G012082P08LogH6 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P08LogH5_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 5 1 = q11EdgeS002G012082P08LogH5 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359335348571267421725625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH6)) = q11EdgeS002G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 5 0 q11EdgeS002G012082P08LogH6 q11EdgeS002G012082P08LogH5 q11EdgeS002G012082P08LogH6_exact hBridge32
theorem q11EdgeS002G012082P08LogH4_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 4 2 = q11EdgeS002G012082P08LogH4 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH4 = N3.frac (1413312640657363341594268) (12317562944761313879660625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36952688834283941638981875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (1 : Int) * (36952688834283941638981875 : Int) = (134083607051652064895929 : Int) * 3359335348571267421725625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH5) = N3.frac (134083607051652064895929) (36952688834283941638981875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36952688834283941638981875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12317562944761313879660625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36952688834283941638981875 + (134083607051652064895929 : Int) * 9) * (12317562944761313879660625 : Int) = (1413312640657363341594268 : Int) * 9 * 36952688834283941638981875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH5)) = N3.frac (1413312640657363341594268) (12317562944761313879660625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12317562944761313879660625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12317562944761313879660625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1413312640657363341594268 : Int) * 12317562944761313879660625 = (1413312640657363341594268 : Int) * 12317562944761313879660625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH5)) = q11EdgeS002G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 4 1 q11EdgeS002G012082P08LogH5 q11EdgeS002G012082P08LogH4 q11EdgeS002G012082P08LogH5_exact hBridge32
theorem q11EdgeS002G012082P08LogH3_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 3 3 = q11EdgeS002G012082P08LogH3 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH3 = N3.frac (42705339005845518073551873145982433101209406560429) (289651772260117928949846940610691105880488062109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH4 = N3.frac (1413312640657363341594268) (12317562944761313879660625) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12317562944761313879660625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41378824608588275564263848658670157982926866015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (1413312640657363341594268 : Int) * (41378824608588275564263848658670157982926866015625 : Int) = (189502056751034644184003498187467874040362934972 : Int) * 3359335348571267421725625 * 12317562944761313879660625 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH4) = N3.frac (189502056751034644184003498187467874040362934972) (41378824608588275564263848658670157982926866015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41378824608588275564263848658670157982926866015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289651772260117928949846940610691105880488062109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41378824608588275564263848658670157982926866015625 + (189502056751034644184003498187467874040362934972 : Int) * 7) * (289651772260117928949846940610691105880488062109375 : Int) = (42705339005845518073551873145982433101209406560429 : Int) * 7 * 41378824608588275564263848658670157982926866015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH4)) = N3.frac (42705339005845518073551873145982433101209406560429) (289651772260117928949846940610691105880488062109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289651772260117928949846940610691105880488062109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289651772260117928949846940610691105880488062109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42705339005845518073551873145982433101209406560429 : Int) * 289651772260117928949846940610691105880488062109375 = (42705339005845518073551873145982433101209406560429 : Int) * 289651772260117928949846940610691105880488062109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH4)) = q11EdgeS002G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 3 2 q11EdgeS002G012082P08LogH4 q11EdgeS002G012082P08LogH3 q11EdgeS002G012082P08LogH4_exact hBridge32
theorem q11EdgeS002G012082P08LogH2_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 2 4 = q11EdgeS002G012082P08LogH2 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH2 = N3.frac (200333573360213106191231872088124131609057089407310058409305666233732640416) (973037437329728630507068824456439710995176569900659962854539626239990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH3 = N3.frac (42705339005845518073551873145982433101209406560429) (289651772260117928949846940610691105880488062109375) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289651772260117928949846940610691105880488062109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (42705339005845518073551873145982433101209406560429 : Int) * (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) = (5726085894267380089818107196836189410021775427178065838397740985734593541 : Int) * 3359335348571267421725625 * 289651772260117928949846940610691105880488062109375 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH3) = N3.frac (5726085894267380089818107196836189410021775427178065838397740985734593541) (973037437329728630507068824456439710995176569900659962854539626239990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 973037437329728630507068824456439710995176569900659962854539626239990234375 + (5726085894267380089818107196836189410021775427178065838397740985734593541 : Int) * 5) * (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) = (200333573360213106191231872088124131609057089407310058409305666233732640416 : Int) * 5 * 973037437329728630507068824456439710995176569900659962854539626239990234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH3)) = N3.frac (200333573360213106191231872088124131609057089407310058409305666233732640416) (973037437329728630507068824456439710995176569900659962854539626239990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200333573360213106191231872088124131609057089407310058409305666233732640416 : Int) * 973037437329728630507068824456439710995176569900659962854539626239990234375 = (200333573360213106191231872088124131609057089407310058409305666233732640416 : Int) * 973037437329728630507068824456439710995176569900659962854539626239990234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH3)) = q11EdgeS002G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 2 3 q11EdgeS002G012082P08LogH3 q11EdgeS002G012082P08LogH2 q11EdgeS002G012082P08LogH3_exact hBridge32
theorem q11EdgeS002G012082P08LogH1_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 1 5 = q11EdgeS002G012082P08LogH1 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH1 = N3.frac (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589) (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH2 = N3.frac (200333573360213106191231872088124131609057089407310058409305666233732640416) (973037437329728630507068824456439710995176569900659962854539626239990234375) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (973037437329728630507068824456439710995176569900659962854539626239990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (200333573360213106191231872088124131609057089407310058409305666233732640416 : Int) * (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) = (26861448129684126298829481644608978342624869630510029668991396354560065289069474056778069419266464 : Int) * 3359335348571267421725625 * 973037437329728630507068824456439710995176569900659962854539626239990234375 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH2) = N3.frac (26861448129684126298829481644608978342624869630510029668991396354560065289069474056778069419266464) (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 + (26861448129684126298829481644608978342624869630510029668991396354560065289069474056778069419266464 : Int) * 3) * (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) = (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589 : Int) * 3 * 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH2)) = N3.frac (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589) (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589 : Int) * 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 = (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589 : Int) * 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH2)) = q11EdgeS002G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 1 4 q11EdgeS002G012082P08LogH2 q11EdgeS002G012082P08LogH1 q11EdgeS002G012082P08LogH2_exact hBridge32
theorem q11EdgeS002G012082P08LogH0_exact : hsum (q11EdgeS002G012082P08LogY ^ 2) 0 6 = q11EdgeS002G012082P08LogH0 := by
  have hBridge1 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt2 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge6 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge8 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P08LogH0 = N3.frac (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556) (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P08LogH1 = N3.frac (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589) (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375) := rfl
  have hInt19 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134083607051652064895929 : Int) * (1116447801031336362224126467547057069844433124649537959523415793156807585782899691405772972983719589 : Int) * (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) = (149697348247166733749057232910209772476526438949515083823090627697099454291333685146602229329729447961185652081412603653181 : Int) * 3359335348571267421725625 * 3268759058704956707775890957707344274505424765057083789563273190406742561481490652046984710693359375 := rfl
  have hBridge23 : ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH1) = N3.frac (149697348247166733749057232910209772476526438949515083823090627697099454291333685146602229329729447961185652081412603653181) (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 + (149697348247166733749057232910209772476526438949515083823090627697099454291333685146602229329729447961185652081412603653181 : Int) * 1) * (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) = (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556 : Int) * 1 * 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH1)) = N3.frac (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556) (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556 : Int) * 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 = (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556 : Int) * 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P08LogY ^ 2) * q11EdgeS002G012082P08LogH1)) = q11EdgeS002G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 0 5 q11EdgeS002G012082P08LogH1 q11EdgeS002G012082P08LogH0 q11EdgeS002G012082P08LogH1_exact hBridge32
theorem q11EdgeS002G012082P08LogP0_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P08LogP0 := by
  have hBridge1 : q11EdgeS002G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P08LogP1_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P08LogP1 := by
  have hBridge1 : q11EdgeS002G012082P08LogP1 = N3.frac (134083607051652064895929) (3359335348571267421725625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134083607051652064895929 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP0 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134083607051652064895929 : Int) * 3359335348571267421725625 = (134083607051652064895929 : Int) * 3359335348571267421725625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP0 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 0 q11EdgeS002G012082P08LogP0 q11EdgeS002G012082P08LogP1 q11EdgeS002G012082P08LogP0_exact hBridge19
theorem q11EdgeS002G012082P08LogP2_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P08LogP2 := by
  have hBridge1 : q11EdgeS002G012082P08LogP2 = N3.frac (17978413679981839343156415679819260897600773041) (11285133984160438790253776906910043086252781640625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP1 = N3.frac (134083607051652064895929) (3359335348571267421725625) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11285133984160438790253776906910043086252781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134083607051652064895929 : Int) * (134083607051652064895929 : Int) * (11285133984160438790253776906910043086252781640625 : Int) = (17978413679981839343156415679819260897600773041 : Int) * 3359335348571267421725625 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP1 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (17978413679981839343156415679819260897600773041) (11285133984160438790253776906910043086252781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11285133984160438790253776906910043086252781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11285133984160438790253776906910043086252781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17978413679981839343156415679819260897600773041 : Int) * 11285133984160438790253776906910043086252781640625 = (17978413679981839343156415679819260897600773041 : Int) * 11285133984160438790253776906910043086252781640625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP1 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 1 q11EdgeS002G012082P08LogP1 q11EdgeS002G012082P08LogP2 q11EdgeS002G012082P08LogP1_exact hBridge19
theorem q11EdgeS002G012082P08LogP3_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P08LogP3 := by
  have hBridge1 : q11EdgeS002G012082P08LogP3 = N3.frac (2410610555278730903749202654024406094803781611246002059289769613850089) (37910549506353063526249434719082066662149736489636102448878167256103515625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP2 = N3.frac (17978413679981839343156415679819260897600773041) (11285133984160438790253776906910043086252781640625) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (11285133984160438790253776906910043086252781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37910549506353063526249434719082066662149736489636102448878167256103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17978413679981839343156415679819260897600773041 : Int) * (134083607051652064895929 : Int) * (37910549506353063526249434719082066662149736489636102448878167256103515625 : Int) = (2410610555278730903749202654024406094803781611246002059289769613850089 : Int) * 11285133984160438790253776906910043086252781640625 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP2 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (2410610555278730903749202654024406094803781611246002059289769613850089) (37910549506353063526249434719082066662149736489636102448878167256103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37910549506353063526249434719082066662149736489636102448878167256103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37910549506353063526249434719082066662149736489636102448878167256103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2410610555278730903749202654024406094803781611246002059289769613850089 : Int) * 37910549506353063526249434719082066662149736489636102448878167256103515625 = (2410610555278730903749202654024406094803781611246002059289769613850089 : Int) * 37910549506353063526249434719082066662149736489636102448878167256103515625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP2 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 2 q11EdgeS002G012082P08LogP2 q11EdgeS002G012082P08LogP3 q11EdgeS002G012082P08LogP2_exact hBridge19
theorem q11EdgeS002G012082P08LogP4_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P08LogP4 := by
  have hBridge1 : q11EdgeS002G012082P08LogP4 = N3.frac (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681) (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP3 = N3.frac (2410610555278730903749202654024406094803781611246002059289769613850089) (37910549506353063526249434719082066662149736489636102448878167256103515625) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (37910549506353063526249434719082066662149736489636102448878167256103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2410610555278730903749202654024406094803781611246002059289769613850089 : Int) * (134083607051652064895929 : Int) * (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 : Int) = (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681 : Int) * 37910549506353063526249434719082066662149736489636102448878167256103515625 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP3 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681) (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681 : Int) * 127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 = (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681 : Int) * 127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP3 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 3 q11EdgeS002G012082P08LogP3 q11EdgeS002G012082P08LogP4 q11EdgeS002G012082P08LogP3_exact hBridge19
theorem q11EdgeS002G012082P08LogP5_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P08LogP5 := by
  have hBridge1 : q11EdgeS002G012082P08LogP5 = N3.frac (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649) (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP4 = N3.frac (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681) (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323223358448558142797131365885115190523832861464362843776559041316603444008287083800792387681 : Int) * (134083607051652064895929 : Int) * (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 : Int) = (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649 : Int) * 127354249040452858744515232118467958746964601235990277515452202223639320577200934495337066650390625 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP4 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649) (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649 : Int) * 427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 = (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649 : Int) * 427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP4 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 4 q11EdgeS002G012082P08LogP4 q11EdgeS002G012082P08LogP5 q11EdgeS002G012082P08LogP4_exact hBridge19
theorem q11EdgeS002G012082P08LogP6_exact : (q11EdgeS002G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P08LogP6 := by
  have hBridge1 : q11EdgeS002G012082P08LogP6 = N3.frac (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921) (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625) := rfl
  have hBridge2 : q11EdgeS002G012082P08LogP5 = N3.frac (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649) (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625) := rfl
  have hBridge3 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hInt4 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge8 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge10 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge9.trans hBridge8
  have hInt11 : (427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43338953784131753621925489001649809001124223504667648066825993373066186325006280767801180768163375728771946686650649 : Int) * (134083607051652064895929 : Int) * (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 : Int) = (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921 : Int) * 427825630592341703803243576627029457598106395207262800934131966123507883152913766287676440415061755254565219974517822265625 * 3359335348571267421725625 := rfl
  have hBridge15 : (q11EdgeS002G012082P08LogP5 * (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921) (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921 : Int) * 1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 = (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921 : Int) * 1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 := rfl
  have hBridge19 : (q11EdgeS002G012082P08LogP5 * (q11EdgeS002G012082P08LogY ^ 2)) = q11EdgeS002G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08LogY ^ 2) 5 q11EdgeS002G012082P08LogP5 q11EdgeS002G012082P08LogP6 q11EdgeS002G012082P08LogP5_exact hBridge19
def q11EdgeS002G012082P08LogPositive : QI := ⟨((79201014303 : Rat) / 274877906944), ((316804060915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P08LogPositive_exact : logPos q11EdgeS002G012082P08LogArgument q11EdgeS002G012082P08LogK = q11EdgeS002G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P08LogArgument q11EdgeS002G012082P08LogK q11EdgeS002G012082P08LogDown q11EdgeS002G012082P08LogUp q11EdgeS002G012082P08LogY q11EdgeS002G012082P08LogH0 q11EdgeS002G012082P08LogP6 q11EdgeS002G012082P08LogPositive
    q11EdgeS002G012082P08LogDown_exact q11EdgeS002G012082P08LogUp_exact q11EdgeS002G012082P08LogY_exact q11EdgeS002G012082P08LogH0_exact q11EdgeS002G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08LogDown = N3.frac (733337342699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P08LogUp = N3.frac (183334335675) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G012082P08LogY = N3.frac (-366174285077) (1832848970475) := rfl
  have hBridge7 : q11EdgeS002G012082P08LogH0 = N3.frac (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556) (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375) := rfl
  have hBridge8 : q11EdgeS002G012082P08LogP6 = N3.frac (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921) (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733337342699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733337342698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832848970475 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832848970474 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366174285077 : Int) * 1 < (0 : Int) * 1832848970475 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366174285076 rfl
  have hBridge16 : q11EdgeS002G012082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P08LogY) = N3.frac (366174285077) (1832848970475) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366174285077) (1832848970475))
  have hInt18 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366174285077 : Int) * (11130555200117270464698975699670632517494590582602593641132477758200468455216120353196964199982981166161692964760703375137556 : Int) * (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) = (-4075723092913026178971794992841089726465970401799321640547631343754660210635253461857487097295531384086413665555231112774655504833051812 : Int) * 1832848970475 * 10980857851870103730949918466760422745018064143653078557309387130503369000924786668050361970653251718200507312679290771484375 := rfl
  have hBridge22 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0) = N3.frac (-4075723092913026178971794992841089726465970401799321640547631343754660210635253461857487097295531384086413665555231112774655504833051812) (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4075723092913026178971794992841089726465970401799321640547631343754660210635253461857487097295531384086413665555231112774655504833051812 : Int) * (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) = (-8151446185826052357943589985682179452931940803598643281095262687509320421270506923714974194591062768172827331110462225549311009666103624 : Int) * 1 * 20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) = N3.frac (-8151446185826052357943589985682179452931940803598643281095262687509320421270506923714974194591062768172827331110462225549311009666103624) (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2634188436072430851303496126638045656535448962691789546059515918320875712206758105220319379153839166123800406633527465181674995096022263922481238842010498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366174285077 : Int) * (5811043249221231342242724897955340393614396418452975781988228329809364663623452372034476238851364033338084222196238051777331690813765307921 : Int) * (2634188436072430851303496126638045656535448962691789546059515918320875712206758105220319379153839166123800406633527465181674995096022263922481238842010498046875 : Int) = (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 1832848970475 * 1437209763873646508617408904698119467423353608707703058546802667276586594721102128086307006688523461890453397387981237440629877600729465484619140625 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) = N3.frac (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917) (2634188436072430851303496126638045656535448962691789546059515918320875712206758105220319379153839166123800406633527465181674995096022263922481238842010498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832848970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366174285077 : Int) * (-366174285077 : Int) * (3359335348571267421725625 : Int) = (134083607051652064895929 : Int) * 1832848970475 * 1832848970475 := rfl
  have hBridge37 : (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) = N3.frac (134083607051652064895929) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P08LogY ^ 2) = (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogY) := pow_two q11EdgeS002G012082P08LogY
  have hBridge39 : (q11EdgeS002G012082P08LogY ^ 2) = N3.frac (134083607051652064895929) (3359335348571267421725625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359335348571267421725625 - (134083607051652064895929 : Int) * 1) * (3359335348571267421725625 : Int) = (3225251741519615356829696 : Int) * 1 * 3359335348571267421725625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2)) = N3.frac (3225251741519615356829696) (3359335348571267421725625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2634188436072430851303496126638045656535448962691789546059515918320875712206758105220319379153839166123800406633527465181674995096022263922481238842010498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359335348571267421725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2529048147737549646578823923774730079023521693222277045093542681062943215195368279875736151317109250729127536948457513006123762070648258560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225251741519615356829696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 3359335348571267421725625 * (2529048147737549646578823923774730079023521693222277045093542681062943215195368279875736151317109250729127536948457513006123762070648258560000000000000000000000 : Int) = (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 2634188436072430851303496126638045656535448962691789546059515918320875712206758105220319379153839166123800406633527465181674995096022263922481238842010498046875 * (3225251741519615356829696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))) = N3.frac (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917) (2529048147737549646578823923774730079023521693222277045093542681062943215195368279875736151317109250729127536948457513006123762070648258560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2529048147737549646578823923774730079023521693222277045093542681062943215195368279875736151317109250729127536948457513006123762070648258560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * (1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 : Int) = (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 1 * 2529048147737549646578823923774730079023521693222277045093542681062943215195368279875736151317109250729127536948457513006123762070648258560000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2)))) = N3.frac (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917) (1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G012082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G012082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183334335675 : Int) * 1099511627776 - (733337342699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733337342699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733337342699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733337342699 : Int) = (1 : Int) * 1099511627776 * (733337342699 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) / q11EdgeS002G012082P08LogDown) = N3.frac (1) (733337342699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8151446185826052357943589985682179452931940803598643281095262687509320421270506923714974194591062768172827331110462225549311009666103624 : Int) * 1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 - (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125) * (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Int) = (-7887139834790631405702953693558738838047386548881485482566002065520414914225293823126291289944768231462616092021489626237944144063138855965004969826002175927213 : Int) * 20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 * 1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) = N3.frac (-7887139834790631405702953693558738838047386548881485482566002065520414914225293823126291289944768231462616092021489626237944144063138855965004969826002175927213) (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7887139834790631405702953693558738838047386548881485482566002065520414914225293823126291289944768231462616092021489626237944144063138855965004969826002175927213 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000) * (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Int) = (5610980132115054746733607208439812197962988885752049070360146388156349155618224988411640708986643231238721498357473185324272914874279805836389712033263749291091 : Int) * 19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogK : Rat) * L2.lo)) = N3.frac (5610980132115054746733607208439812197962988885752049070360146388156349155618224988411640708986643231238721498357473185324272914874279805836389712033263749291091) (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8151446185826052357943589985682179452931940803598643281095262687509320421270506923714974194591062768172827331110462225549311009666103624 : Int) * 1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 + (2127854607335111523755354899313184547705931384541887737312734522297781873401904260660284164757542116573844183899521083408467741078426119978436940194917 : Int) * 20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125) * (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) = (-39435698846263547498907593809469039696006512397693994193379298781440958137268060611738200308040079784651594507735443810663473875411662153747402372450722089618847 : Int) * 20126254008732439676703014455587031336682132300972057539328808488196314341864024567445111513362904574914824647666947004368305206298828125 * 1264524073868774823289411961887365039511760846611138522546771340531471607597684139937868075658554625364563768474228756503061881035324129280000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) = N3.frac (-39435698846263547498907593809469039696006512397693994193379298781440958137268060611738200308040079784651594507735443810663473875411662153747402372450722089618847) (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733337342699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39435698846263547498907593809469039696006512397693994193379298781440958137268060611738200308040079784651594507735443810663473875411662153747402372450722089618847 : Int) * 733337342699 + (1 : Int) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000) * (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) = (-39435698846130773197070545909064714944352581065998208839067280529448002029111976840152600181274843611506045591825564073554014531922750220307402372450722089618847 : Int) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 * 733337342699 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) / q11EdgeS002G012082P08LogDown)) = N3.frac (-39435698846130773197070545909064714944352581065998208839067280529448002029111976840152600181274843611506045591825564073554014531922750220307402372450722089618847) (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39435698846130773197070545909064714944352581065998208839067280529448002029111976840152600181274843611506045591825564073554014531922750220307402372450722089618847 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000) * (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Int) = (28054900988397657565209626954615935897092580828234791033605867324124875986341718610757983127167235380775858201894958690410142172936858702950306801685327494427233 : Int) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) / q11EdgeS002G012082P08LogDown)) + ((q11EdgeS002G012082P08LogK : Rat) * L2.hi)) = N3.frac (28054900988397657565209626954615935897092580828234791033605867324124875986341718610757983127167235380775858201894958690410142172936858702950306801685327494427233) (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316804057212 : Int) * 19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 ≤ (5610980132115054746733607208439812197962988885752049070360146388156349155618224988411640708986643231238721498357473185324272914874279805836389712033263749291091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4949717511473399798795089953873394706919021153298814240574896520270454347528684404658115308632755937119962919479875561643757731921930155449719640980231464943616 rfl
  have hInt115 : (5610980132115054746733607208439812197962988885752049070360146388156349155618224988411640708986643231238721498357473185324272914874279805836389712033263749291091 : Int) * 1099511627776 < ((316804057212 : Int)+1) * 19473670737579132278656944213065421608481117037811533247220278644184662757004335755043168365141741230614282034503122850147152967943991590912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14523953226105732479861854259192026901562095884512719006645382123914208409475651350385053056508985293494319115023247288503395236022061435462280359019768535056383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogK : Rat) * L2.lo))) = N3.frac (316804057212) 1099511627776 := root129_rdn_cert (316804057212 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316804060915 : Int)-1) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 < (28054900988397657565209626954615935897092580828234791033605867324124875986341718610757983127167235380775858201894958690410142172936858702950306801685327494427233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11626102994586916610105245520216066897244249554649816531175630763972749577842906088779865952841392883370571754912948024370200411058801091798853533334524613623807 rfl
  have hInt119 : (28054900988397657565209626954615935897092580828234791033605867324124875986341718610757983127167235380775858201894958690410142172936858702950306801685327494427233 : Int) * 1099511627776 ≤ (316804060915 : Int) * 97368353687895661393284721065327108042405585189057666236101393220923313785021678775215841825708706153071410172515614250735764839719957954560000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85742250693308744783179475545111041145161335634407849704925762456950564207178772686435975872867313269700838417602666226365564428661156862761146466665475386376192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) / q11EdgeS002G012082P08LogDown)) + ((q11EdgeS002G012082P08LogK : Rat) * L2.hi))) = N3.frac (316804060915) 1099511627776 := root129_rup_cert (316804060915 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P08LogPositive.lo = N3.frac (79201014303) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G012082P08LogPositive.hi = N3.frac (316804060915) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316804057212 : Int) * 274877906944 = (79201014303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogK : Rat) * L2.lo))) = q11EdgeS002G012082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316804060915 : Int) * 1099511627776 = (316804060915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P08LogY * q11EdgeS002G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P08LogY) * q11EdgeS002G012082P08LogP6) / ((1 : Rat) - (q11EdgeS002G012082P08LogY ^ 2))))) + ((q11EdgeS002G012082P08LogUp - q11EdgeS002G012082P08LogDown) / q11EdgeS002G012082P08LogDown)) + ((q11EdgeS002G012082P08LogK : Rat) * L2.hi))) = q11EdgeS002G012082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P08LogValue : QI := ⟨((79201014303 : Rat) / 274877906944), ((316804060915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P08LogValue_exact : logI q11EdgeS002G012082P08LogArgument = q11EdgeS002G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P08LogArgument q11EdgeS002G012082P08LogK q11EdgeS002G012082P08LogPositive q11EdgeS002G012082P08LogValue q11EdgeS002G012082P08LogK_exact q11EdgeS002G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08LogArgument = N3.frac (2105375877736535360112971052724884294094001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (2105375877736535360112971052724884294094001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105375877736535360112971052724884294094000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P08LogPositive.lo = N3.frac (79201014303) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G012082P08LogPositive.hi = N3.frac (316804060915) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P08LogValue.lo = N3.frac (79201014303) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G012082P08LogValue.hi = N3.frac (316804060915) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79201014303 : Int) * 274877906944 = (79201014303 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G012082P08LogPositive.lo = q11EdgeS002G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316804060915 : Int) * 1099511627776 = (316804060915 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P08LogPositive.hi = q11EdgeS002G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P08AtanMagnitude : Rat := ((1436660607142273015751 : Rat) / 203426098675000000000)
def q11EdgeS002G012082P08AtanReduced : Rat := ((203426098675000000000 : Rat) / 1436660607142273015751)
def q11EdgeS002G012082P08AtanRatio : Rat := ((-622956212442273015751 : Rat) / 5950068527244092063004)
def q11EdgeS002G012082P08AtanDown : Rat := ((-28778979437 : Rat) / 274877906944)
def q11EdgeS002G012082P08AtanUp : Rat := ((-115115917747 : Rat) / 1099511627776)
def q11EdgeS002G012082P08AtanIndex : Nat := 1
theorem q11EdgeS002G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P08AtanArgument = q11EdgeS002G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P08AtanArgument = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (1436660607142273015751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436660607142273015751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P08AtanMagnitude = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1436660607142273015751 : Int) * 203426098675000000000 = (1436660607142273015751 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082P08AtanArgument = q11EdgeS002G012082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P08AtanMagnitude = q11EdgeS002G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P08AtanMagnitude = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (1436660607142273015751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233234508467273015750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (1436660607142273015751 : Int) = (203426098675000000000 : Int) * 1 * (1436660607142273015751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P08AtanMagnitude) = N3.frac (203426098675000000000) (1436660607142273015751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P08AtanReduced = N3.frac (203426098675000000000) (1436660607142273015751) := rfl
  have hInt14 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 1436660607142273015751 = (203426098675000000000 : Int) * 1436660607142273015751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P08AtanMagnitude) = q11EdgeS002G012082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P08AtanIndex_exact : atIdx q11EdgeS002G012082P08AtanReduced = q11EdgeS002G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P08AtanReduced = N3.frac (203426098675000000000) (1436660607142273015751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1436660607142273015751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1436660607142273015750 rfl
  have hInt12 : (1 : Int) * 1436660607142273015751 ≤ (203426098675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190748182257726984249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G012082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1436660607142273015751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1436660607142273015750 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (203426098675000000000 : Int) * 8 < (3 : Int) * 1436660607142273015751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682573032026819047252 rfl
  have hBridge25 : q11EdgeS002G012082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G012082P08AtanIndex]
theorem q11EdgeS002G012082P08AtanRatio_exact : (q11EdgeS002G012082P08AtanReduced - (q11EdgeS002G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P08AtanReduced * ((q11EdgeS002G012082P08AtanIndex : Rat) / 4)) = q11EdgeS002G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P08AtanReduced = N3.frac (203426098675000000000) (1436660607142273015751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G012082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G012082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5746642428569092063004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 4 - (1 : Int) * 1436660607142273015751) * (5746642428569092063004 : Int) = (-622956212442273015751 : Int) * 1436660607142273015751 * 4 := rfl
  have hBridge16 : (q11EdgeS002G012082P08AtanReduced - ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-622956212442273015751) (5746642428569092063004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (1 : Int) * (1436660607142273015751 : Int) = (50856524668750000000 : Int) * 1436660607142273015751 * 4 := rfl
  have hBridge22 : (q11EdgeS002G012082P08AtanReduced * ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (50856524668750000000) (1436660607142273015751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1436660607142273015751 + (50856524668750000000 : Int) * 1) * (1436660607142273015751 : Int) = (1487517131811023015751 : Int) * 1 * 1436660607142273015751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P08AtanReduced * ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1487517131811023015751) (1436660607142273015751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5746642428569092063004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1436660607142273015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5950068527244092063004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1487517131811023015751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-622956212442273015751 : Int) * 1436660607142273015751 * (5950068527244092063004 : Int) = (-622956212442273015751 : Int) * 5746642428569092063004 * (1487517131811023015751 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P08AtanReduced - ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P08AtanReduced * ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-622956212442273015751) (5950068527244092063004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P08AtanRatio = N3.frac (-622956212442273015751) (5950068527244092063004) := rfl
  have hInt35 : (5950068527244092063004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5950068527244092063004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-622956212442273015751 : Int) * 5950068527244092063004 = (-622956212442273015751 : Int) * 5950068527244092063004 := rfl
  have hBridge38 : ((q11EdgeS002G012082P08AtanReduced - ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P08AtanReduced * ((q11EdgeS002G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P08AtanDown_exact : rdn q11EdgeS002G012082P08AtanRatio = q11EdgeS002G012082P08AtanDown := by
  have hBridge1 : q11EdgeS002G012082P08AtanRatio = N3.frac (-622956212442273015751) (5950068527244092063004) := rfl
  have hInt2 : 0 < (5950068527244092063004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115115917748 : Int) * 5950068527244092063004 ≤ (-622956212442273015751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1619131061925600695216 rfl
  have hInt4 : (-622956212442273015751 : Int) * 1099511627776 < ((-115115917748 : Int)+1) * 5950068527244092063004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4330937465318491367787 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P08AtanRatio) = N3.frac (-115115917748) 1099511627776 := root129_rdn_cert (-115115917748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115115917748 : Int) * 274877906944 = (-28778979437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P08AtanRatio) = q11EdgeS002G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P08AtanUp_exact : rup q11EdgeS002G012082P08AtanRatio = q11EdgeS002G012082P08AtanUp := by
  have hBridge1 : q11EdgeS002G012082P08AtanRatio = N3.frac (-622956212442273015751) (5950068527244092063004) := rfl
  have hInt2 : 0 < (5950068527244092063004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115115917747 : Int)-1) * 5950068527244092063004 < (-622956212442273015751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619131061925600695215 rfl
  have hInt4 : (-622956212442273015751 : Int) * 1099511627776 ≤ (-115115917747 : Int) * 5950068527244092063004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4330937465318491367788 rfl
  have hBridge5 : (rup q11EdgeS002G012082P08AtanRatio) = N3.frac (-115115917747) 1099511627776 := root129_rup_cert (-115115917747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P08AtanUp = N3.frac (-115115917747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115115917747 : Int) * 1099511627776 = (-115115917747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P08AtanRatio) = q11EdgeS002G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P08AtanH0 : Rat := ((8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G012082P08AtanH1 : Rat := ((37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G012082P08AtanH2 : Rat := ((296611128275445905986854330002396517914745152976284226307689146397060253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G012082P08AtanH3 : Rat := ((560414698770134184085004185640601707638946815279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G012082P08AtanH4 : Rat := ((823682434068140138077775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P08AtanP1 : Rat := ((828229657435268836969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G012082P08AtanP2 : Rat := ((685964365455342768280706539702345901106961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G012082P08AtanP3 : Rat := ((568136031413880101344485183952118827027006753158148204140041209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G012082P08AtanP4 : Rat := ((470547110674551051009371043142071199772710917728190467270528347037707040845162655521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G012082P08AtanP5 : Rat := ((389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G012082P08AtanP6 : Rat := ((322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G012082P08AtanH6_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 6 0 = q11EdgeS002G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P08AtanH5_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 5 1 = q11EdgeS002G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-828229657435268836969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH6)) = q11EdgeS002G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 5 0 q11EdgeS002G012082P08AtanH6 q11EdgeS002G012082P08AtanH5 q11EdgeS002G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a0070d2f74f1ce4f : q11EdgeS002G012082P08AtanH4 = N3.frac (823682434068140138077775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanH4_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 4 2 = q11EdgeS002G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH4 = N3.frac (823682434068140138077775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0070d2f74f1ce4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-828229657435268836969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-828229657435268836969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH5) = N3.frac (-828229657435268836969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-828229657435268836969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823682434068140138077775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH5)) = N3.frac (823682434068140138077775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823682434068140138077775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823682434068140138077775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH5)) = q11EdgeS002G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 4 1 q11EdgeS002G012082P08AtanH5 q11EdgeS002G012082P08AtanH4 q11EdgeS002G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_213359a639131683 : q11EdgeS002G012082P08AtanH3 = N3.frac (560414698770134184085004185640601707638946815279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanH3_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 3 3 = q11EdgeS002G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH3 = N3.frac (560414698770134184085004185640601707638946815279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_213359a639131683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH4 = N3.frac (823682434068140138077775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0070d2f74f1ce4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-828229657435268836969 : Int) * (823682434068140138077775 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-682198220203704116296722608771195195517263975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH4) = N3.frac (-682198220203704116296722608771195195517263975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-682198220203704116296722608771195195517263975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560414698770134184085004185640601707638946815279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH4)) = N3.frac (560414698770134184085004185640601707638946815279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560414698770134184085004185640601707638946815279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560414698770134184085004185640601707638946815279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH4)) = q11EdgeS002G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 3 2 q11EdgeS002G012082P08AtanH4 q11EdgeS002G012082P08AtanH3 q11EdgeS002G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_353858c3429ba99e : q11EdgeS002G012082P08AtanH2 = N3.frac (296611128275445905986854330002396517914745152976284226307689146397060253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanH2_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 2 4 = q11EdgeS002G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH2 = N3.frac (296611128275445905986854330002396517914745152976284226307689146397060253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_353858c3429ba99e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH3 = N3.frac (560414698770134184085004185640601707638946815279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_213359a639131683
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-828229657435268836969 : Int) * (560414698770134184085004185640601707638946815279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-464152073984077611282706656495429398908700876169128272557536809249351 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH3) = N3.frac (-464152073984077611282706656495429398908700876169128272557536809249351) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-464152073984077611282706656495429398908700876169128272557536809249351 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296611128275445905986854330002396517914745152976284226307689146397060253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH3)) = N3.frac (296611128275445905986854330002396517914745152976284226307689146397060253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296611128275445905986854330002396517914745152976284226307689146397060253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296611128275445905986854330002396517914745152976284226307689146397060253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH3)) = q11EdgeS002G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 2 3 q11EdgeS002G012082P08AtanH3 q11EdgeS002G012082P08AtanH2 q11EdgeS002G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce295963156d5446 : q11EdgeS002G012082P08AtanH1 = N3.frac (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanH1_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 1 5 = q11EdgeS002G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH1 = N3.frac (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce295963156d5446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH2 = N3.frac (296611128275445905986854330002396517914745152976284226307689146397060253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_353858c3429ba99e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-828229657435268836969 : Int) * (296611128275445905986854330002396517914745152976284226307689146397060253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-245662133163061145074062818425620275633488588627486909721344982207187847044756014003926893157 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH2) = N3.frac (-245662133163061145074062818425620275633488588627486909721344982207187847044756014003926893157) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-245662133163061145074062818425620275633488588627486909721344982207187847044756014003926893157 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH2)) = N3.frac (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH2)) = q11EdgeS002G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 1 4 q11EdgeS002G012082P08AtanH2 q11EdgeS002G012082P08AtanH1 q11EdgeS002G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea0a87cc01284668 : q11EdgeS002G012082P08AtanH0 = N3.frac (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanH0_exact : hsum (-q11EdgeS002G012082P08AtanDown ^ 2) 0 6 = q11EdgeS002G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge8 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (-828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P08AtanH0 = N3.frac (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea0a87cc01284668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P08AtanH1 = N3.frac (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce295963156d5446
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-828229657435268836969 : Int) * (37398762709498241729166813503379688140597647326319015002034530521861778572581706316265256615323 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-30974764427390635338093823730691989848461958427860024972017423600082845137608005214656551267532248768864975634275987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH1) = N3.frac (-30974764427390635338093823730691989848461958427860024972017423600082845137608005214656551267532248768864975634275987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-30974764427390635338093823730691989848461958427860024972017423600082845137608005214656551267532248768864975634275987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH1)) = N3.frac (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P08AtanDown ^ 2)) * q11EdgeS002G012082P08AtanH1)) = q11EdgeS002G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P08AtanDown ^ 2) 0 5 q11EdgeS002G012082P08AtanH1 q11EdgeS002G012082P08AtanH0 q11EdgeS002G012082P08AtanH1_exact hBridge33
theorem q11EdgeS002G012082P08AtanP0_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aca031c451676b1f : q11EdgeS002G012082P08AtanP1 = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP1_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP1 = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aca031c451676b1f
  have hBridge2 : q11EdgeS002G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP0 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828229657435268836969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (828229657435268836969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP0 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 0 q11EdgeS002G012082P08AtanP0 q11EdgeS002G012082P08AtanP1 q11EdgeS002G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca126ecf06963056 : q11EdgeS002G012082P08AtanP2 = N3.frac (685964365455342768280706539702345901106961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP2_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP2 = N3.frac (685964365455342768280706539702345901106961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca126ecf06963056
  have hBridge2 : q11EdgeS002G012082P08AtanP1 = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aca031c451676b1f
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828229657435268836969 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (685964365455342768280706539702345901106961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP1 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (685964365455342768280706539702345901106961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (685964365455342768280706539702345901106961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (685964365455342768280706539702345901106961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP1 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 1 q11EdgeS002G012082P08AtanP1 q11EdgeS002G012082P08AtanP2 q11EdgeS002G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c0e776b8995543d : q11EdgeS002G012082P08AtanP3 = N3.frac (568136031413880101344485183952118827027006753158148204140041209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP3_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP3 = N3.frac (568136031413880101344485183952118827027006753158148204140041209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c0e776b8995543d
  have hBridge2 : q11EdgeS002G012082P08AtanP2 = N3.frac (685964365455342768280706539702345901106961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca126ecf06963056
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (685964365455342768280706539702345901106961 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (568136031413880101344485183952118827027006753158148204140041209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP2 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (568136031413880101344485183952118827027006753158148204140041209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568136031413880101344485183952118827027006753158148204140041209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (568136031413880101344485183952118827027006753158148204140041209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP2 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 2 q11EdgeS002G012082P08AtanP2 q11EdgeS002G012082P08AtanP3 q11EdgeS002G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18cb68c4dee5e47e : q11EdgeS002G012082P08AtanP4 = N3.frac (470547110674551051009371043142071199772710917728190467270528347037707040845162655521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP4_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP4 = N3.frac (470547110674551051009371043142071199772710917728190467270528347037707040845162655521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18cb68c4dee5e47e
  have hBridge2 : q11EdgeS002G012082P08AtanP3 = N3.frac (568136031413880101344485183952118827027006753158148204140041209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8c0e776b8995543d
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568136031413880101344485183952118827027006753158148204140041209 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (470547110674551051009371043142071199772710917728190467270528347037707040845162655521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP3 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (470547110674551051009371043142071199772710917728190467270528347037707040845162655521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470547110674551051009371043142071199772710917728190467270528347037707040845162655521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (470547110674551051009371043142071199772710917728190467270528347037707040845162655521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP3 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 3 q11EdgeS002G012082P08AtanP3 q11EdgeS002G012082P08AtanP4 q11EdgeS002G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0817f5a39e0592f2 : q11EdgeS002G012082P08AtanP5 = N3.frac (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP5_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP5 = N3.frac (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0817f5a39e0592f2
  have hBridge2 : q11EdgeS002G012082P08AtanP4 = N3.frac (470547110674551051009371043142071199772710917728190467270528347037707040845162655521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18cb68c4dee5e47e
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470547110674551051009371043142071199772710917728190467270528347037707040845162655521 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP4 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP4 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 4 q11EdgeS002G012082P08AtanP4 q11EdgeS002G012082P08AtanP5 q11EdgeS002G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1358e49db1d879e1 : q11EdgeS002G012082P08AtanP6 = N3.frac (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanP6_exact : (q11EdgeS002G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P08AtanP6 = N3.frac (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1358e49db1d879e1
  have hBridge2 : q11EdgeS002G012082P08AtanP5 = N3.frac (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0817f5a39e0592f2
  have hBridge3 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28778979437 : Int) * (-28778979437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (828229657435268836969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P08AtanDown ^ 2) = (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanDown) := pow_two q11EdgeS002G012082P08AtanDown
  have hBridge10 : (q11EdgeS002G012082P08AtanDown ^ 2) = N3.frac (828229657435268836969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389721072281138949208916043886355359525966495909032748241937527429572602010922816348583514175257256755849 : Int) * (828229657435268836969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P08AtanP5 * (q11EdgeS002G012082P08AtanDown ^ 2)) = N3.frac (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P08AtanP5 * (q11EdgeS002G012082P08AtanDown ^ 2)) = q11EdgeS002G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P08AtanDown ^ 2) 5 q11EdgeS002G012082P08AtanP5 q11EdgeS002G012082P08AtanP6 q11EdgeS002G012082P08AtanP5_exact hBridge19
def q11EdgeS002G012082P08AtanSeries : QI := ⟨((-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081 : Rat) / (3465 * 2 ^ 494)), ((-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G012082P08AtanShifted : QI := ⟨((2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207 : Rat) / (330448150634765625 * 2 ^ 494)), ((2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS002G012082P08AtanPositive : QI := ⟨((24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Rat) / (330448150634765625 * 2 ^ 494)), ((24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS002G012082P08AtanValue : QI := ⟨((1572449984675 : Rat) / 1099511627776), ((1572449984677 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33ef1ea69dafc8b0 : q11EdgeS002G012082P08AtanSeries.lo = N3.frac (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b92bc3824597a16e : q11EdgeS002G012082P08AtanSeries.hi = N3.frac (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanSeries_exact : atser q11EdgeS002G012082P08AtanRatio = q11EdgeS002G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P08AtanRatio q11EdgeS002G012082P08AtanDown q11EdgeS002G012082P08AtanUp q11EdgeS002G012082P08AtanH0 q11EdgeS002G012082P08AtanP6 q11EdgeS002G012082P08AtanSeries
    q11EdgeS002G012082P08AtanDown_exact q11EdgeS002G012082P08AtanUp_exact q11EdgeS002G012082P08AtanH0_exact q11EdgeS002G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08AtanDown = N3.frac (-28778979437) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G012082P08AtanUp = N3.frac (-115115917747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P08AtanH0 = N3.frac (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea0a87cc01284668
  have hBridge7 : q11EdgeS002G012082P08AtanP6 = N3.frac (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1358e49db1d879e1
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28778979437 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28778979436 rfl
  have hBridge11 : q11EdgeS002G012082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-28778979437 : Int) * (8502022202479288769071085797956659374814119077332313269055534866756881276002256667819745484555982294693320398516543853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-244679522138068901903481819770657436764988808623816056385791486341432821120319266208780594922610215534315141970160260849795750761 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) = N3.frac (-244679522138068901903481819770657436764988808623816056385791486341432821120319266208780594922610215534315141970160260849795750761) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G012082P08AtanDown) = N3.frac (28778979437) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28778979437) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28778979437 : Int) * (322778550190713357346763890586644695427881373649337388108172252107424934815529716971902801287701881155288901398288812218181681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9289237258643212139443750885687165556544125968729594341040377575053562114077195112996820625021469558754277097135674273814204955029093597 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) = N3.frac (9289237258643212139443750885687165556544125968729594341040377575053562114077195112996820625021469558754277097135674273814204955029093597) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9289237258643212139443750885687165556544125968729594341040377575053562114077195112996820625021469558754277097135674273814204955029093597 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (714556712203324010726442375822089658195701997594584180080029044234889393390553470230524663463189966058021315164282636447246535002237969 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat)) = N3.frac (714556712203324010726442375822089658195701997594584180080029044234889393390553470230524663463189966058021315164282636447246535002237969) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-244679522138068901903481819770657436764988808623816056385791486341432821120319266208780594922610215534315141970160260849795750761 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (714556712203324010726442375822089658195701997594584180080029044234889393390553470230524663463189966058021315164282636447246535002237969 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) - (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat))) = N3.frac (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-244679522138068901903481819770657436764988808623816056385791486341432821120319266208780594922610215534315141970160260849795750761 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (714556712203324010726442375822089658195701997594584180080029044234889393390553470230524663463189966058021315164282636447246535002237969 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-18487461990227571002949729687005922714030528543432300548840586576541795257294369353454923907336607680250650778534142883584569975734472227244258839399911 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) + (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat))) = N3.frac (-18487461990227571002949729687005922714030528543432300548840586576541795257294369353454923907336607680250650778534142883584569975734472227244258839399911) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-115115917747 : Int) * 274877906944 - (-28778979437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G012082P08AtanUp - q11EdgeS002G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-18487461990227571002949729687005922714030528543432300548840586576541795257294369353454923907336607680250650778534142883584569975734472227244258839399911 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) + (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P08AtanUp - q11EdgeS002G012082P08AtanDown)) = N3.frac (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G012082P08AtanSeries.lo = N3.frac (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ef1ea69dafc8b0
  have hBridge53 : q11EdgeS002G012082P08AtanSeries.hi = N3.frac (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b92bc3824597a16e
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) - (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat))) = q11EdgeS002G012082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G012082P08AtanDown * q11EdgeS002G012082P08AtanH0) + (((-q11EdgeS002G012082P08AtanDown) * q11EdgeS002G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P08AtanUp - q11EdgeS002G012082P08AtanDown)) = q11EdgeS002G012082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_113046e3e6e67b26 : q11EdgeS002G012082P08AtanShifted.lo = N3.frac (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3df25f1866258445 : q11EdgeS002G012082P08AtanShifted.hi = N3.frac (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanShifted_exact : atanS q11EdgeS002G012082P08AtanReduced = q11EdgeS002G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P08AtanReduced q11EdgeS002G012082P08AtanRatio q11EdgeS002G012082P08AtanIndex q11EdgeS002G012082P08AtanSeries q11EdgeS002G012082P08AtanShifted
    q11EdgeS002G012082P08AtanIndex_exact q11EdgeS002G012082P08AtanRatio_exact q11EdgeS002G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G012082P08AtanSeries.lo = N3.frac (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ef1ea69dafc8b0
  have hBridge9 : q11EdgeS002G012082P08AtanSeries.hi = N3.frac (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b92bc3824597a16e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-18487461990232522880965298722400256959694975624763596763683917044909749858570917136951120442885305216168450684998924971298658454405051645731824348525081 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G012082P08AtanSeries.lo) = N3.frac (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-18487461990066387247449935902957704666393284657894037040694566923493771990724070784922896783859791552844366570235388186793164388115931593987097253285351 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G012082P08AtanSeries.hi) = N3.frac (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G012082P08AtanShifted.lo = N3.frac (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_113046e3e6e67b26
  have hBridge21 : q11EdgeS002G012082P08AtanShifted.hi = N3.frac (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3df25f1866258445
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G012082P08AtanSeries.lo) = q11EdgeS002G012082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G012082P08AtanSeries.hi) = q11EdgeS002G012082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G012082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_57e80a25625cac04 : q11EdgeS002G012082P08AtanPositive.lo = N3.frac (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e24821f596b91106 : q11EdgeS002G012082P08AtanPositive.hi = N3.frac (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P08AtanPositive_exact : atanP q11EdgeS002G012082P08AtanMagnitude = q11EdgeS002G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P08AtanMagnitude q11EdgeS002G012082P08AtanReduced q11EdgeS002G012082P08AtanShifted q11EdgeS002G012082P08AtanPositive
    q11EdgeS002G012082P08AtanReduced_exact q11EdgeS002G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08AtanMagnitude = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (1436660607142273015751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233234508467273015750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P08AtanShifted.lo = N3.frac (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_113046e3e6e67b26
  have hBridge24 : q11EdgeS002G012082P08AtanShifted.hi = N3.frac (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3df25f1866258445
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2377366342039035554367052429424028465799847214122302788258009364274982605881405418527370582437837226417604893255477975101541457827184303028593406807921217811819117769 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P08AtanShifted.hi) = N3.frac (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2377366342023191625660901454558705741918692518255796860820197666032406151996986549939887829955665468722403190713344539468646129777066103138104410178197749725904913207 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P08AtanShifted.lo) = N3.frac (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P08AtanPositive.lo = N3.frac (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57e80a25625cac04
  have hBridge46 : q11EdgeS002G012082P08AtanPositive.hi = N3.frac (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e24821f596b91106
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P08AtanShifted.hi) = q11EdgeS002G012082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P08AtanShifted.lo) = q11EdgeS002G012082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P08AtanValue_exact : atanI q11EdgeS002G012082P08AtanArgument = q11EdgeS002G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P08AtanArgument q11EdgeS002G012082P08AtanMagnitude q11EdgeS002G012082P08AtanPositive q11EdgeS002G012082P08AtanValue
    q11EdgeS002G012082P08AtanMagnitude_exact q11EdgeS002G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08AtanArgument = N3.frac (1436660607142273015751) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (1436660607142273015751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436660607142273015751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P08AtanPositive.lo = N3.frac (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57e80a25625cac04
  have hBridge10 : q11EdgeS002G012082P08AtanPositive.hi = N3.frac (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e24821f596b91106
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1572449984675 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14008034862733924428235253321723886608020672416244844381044262042536679718549453364713821478018192725801806095587658010617788753871555603779742128870588115629046235136 rfl
  have hInt13 : (24171199213566138622570024051910720234380381658740759004188757918523464858851422231836952661863206054182379892427233596823682809072974651792479423771239215901796877111 : Int) * 1099511627776 < ((1572449984675 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2893306897961252261979175430203177844196347215527225990404142434185059461154433937968773283098994274305694398686832533652097551954591128386344527129411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P08AtanPositive.lo) = N3.frac (1572449984675) 1099511627776 := root129_rdn_cert (1572449984675 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1572449984677 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14527277037021808650303272979975403416018317522605660492371298992026409708268785830438480989204272638738637391725151159791224851256424904464673542490887378286074134527 rfl
  have hInt17 : (24171199213581982551360681735579518841712608498366900253887654714924901664593083122808044110243897248390994568774952967457115639594465304404317851930093417648541514953 : Int) * 1099511627776 ≤ (1572449984677 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2374064723673368039911155771951661036198702109166409879077105484695329471435101472244113771912914361368863102549339384478661454569721827701413113509112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS002G012082P08AtanPositive.hi) = N3.frac (1572449984677) 1099511627776 := root129_rup_cert (1572449984677 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P08AtanValue.lo = N3.frac (1572449984675) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P08AtanValue.hi = N3.frac (1572449984677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572449984675 : Int) * 1099511627776 = (1572449984675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P08AtanPositive.lo) = q11EdgeS002G012082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572449984677 : Int) * 1099511627776 = (1572449984677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P08AtanPositive.hi) = q11EdgeS002G012082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P08 : EV := ⟨⟨((-410796419089 : Rat) / 549755813888), ((-205398209015 : Rat) / 274877906944)⟩, ⟨((79201014303 : Rat) / 549755813888), ((316804060915 : Rat) / 2199023255552)⟩, ⟨((1572449984675 : Rat) / 1099511627776), ((1572449984677 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P08AtU_exact : edge q11EdgeS002G012082P08U q11EdgeS002G012082Y = q11EdgeS002G012082P08 := by
  refine q11Edge082_exact q11EdgeS002G012082P08U q11EdgeS002G012082Y q11EdgeS002G012082P08LogArgument q11EdgeS002G012082P08AtanArgument q11EdgeS002G012082P08LogValue q11EdgeS002G012082P08AtanValue q11EdgeS002G012082P08
    q11EdgeS002G012082P08LogArgument_exact q11EdgeS002G012082P08AtanArgument_exact q11EdgeS002G012082P08LogValue_exact q11EdgeS002G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P08U = N3.frac (1436660607142273015751) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (1436660607142273015751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436660607142273015751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P08LogValue.lo = N3.frac (79201014303) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G012082P08LogValue.hi = N3.frac (316804060915) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79201014303 : Int) * (549755813888 : Int) = (79201014303 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) = N3.frac (79201014303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316804060915 : Int) * (2199023255552 : Int) = (316804060915 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) = N3.frac (316804060915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P08AtanValue.lo = N3.frac (1572449984675) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P08AtanValue.hi = N3.frac (1572449984677) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79201014303 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470554799585 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470554799585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10625620745083092222160666624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1436660607142273015751 : Int) * (-470554799585 : Int) * (10625620745083092222160666624000 : Int) = (-10400423754853795361662543896359 : Int) * 1256312950191206245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10400423754853795361662543896359) (10625620745083092222160666624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1572449984675 : Int) * (4316658427690006215252770816 : Int) = (999616767949996211892578125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.lo) = N3.frac (999616767949996211892578125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10625620745083092222160666624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138133069686080198888088666112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10400423754853795361662543896359 : Int) * 4316658427690006215252770816 + (999616767949996211892578125 : Int) * 10625620745083092222160666624000) * (138133069686080198888088666112000 : Int) = (-103217772238699460921050570652667 : Int) * 10625620745083092222160666624000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.lo)) = N3.frac (-103217772238699460921050570652667) (138133069686080198888088666112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316804060915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882219194637 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882219194637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1436660607142273015751 : Int) * (-1882219194637 : Int) * (2762661393721603977761773322240000 : Int) = (-2704110170942032565784424435727387 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2704110170942032565784424435727387) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (332050648283846631942520832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1572449984677 : Int) * (332050648283846631942520832 : Int) = (76893597534712894231484375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.hi) = N3.frac (76893597534712894231484375) (332050648283846631942520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (332050648283846631942520832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2704110170942032565784424435727387 : Int) * 332050648283846631942520832 + (76893597534712894231484375 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-2064355439453221285778474435727387 : Int) * 2762661393721603977761773322240000 * 332050648283846631942520832 := rfl
  have hBridge77 : ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.hi)) = N3.frac (-2064355439453221285778474435727387) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138133069686080198888088666112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-821592838178 : Int) * 138133069686080198888088666112000 ≤ (-103217772238699460921050570652667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41218205633473826344700538257408 rfl
  have hInt80 : (-103217772238699460921050570652667 : Int) * 1099511627776 < ((-821592838178 : Int)+1) * 138133069686080198888088666112000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96914864052606372543388127854591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.lo))) = N3.frac (-821592838178) 1099511627776 := root129_rdn_cert (-821592838178 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-821592836060 : Int)-1) * 2762661393721603977761773322240000 < (-2064355439453221285778474435727387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516404242172012683149274343538687 rfl
  have hInt84 : (-2064355439453221285778474435727387 : Int) * 1099511627776 ≤ (-821592836060 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246257151549591294612498978701312 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.hi))) = N3.frac (-821592836060) 1099511627776 := root129_rup_cert (-821592836060 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P08.g.lo = N3.frac (-410796419089) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-821592838178 : Int) * 549755813888 = (-410796419089 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.lo))) = q11EdgeS002G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P08.g.hi = N3.frac (-205398209015) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-821592836060 : Int) * 274877906944 = (-205398209015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P08AtanValue.hi))) = q11EdgeS002G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P08.l.lo = N3.frac (79201014303) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79201014303 : Int) * 549755813888 = (79201014303 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.lo) = q11EdgeS002G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P08.l.hi = N3.frac (316804060915) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316804060915 : Int) * 2199023255552 = (316804060915 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P08LogValue.hi) = q11EdgeS002G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P08.a.lo = N3.frac (1572449984675) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1572449984675 : Int) * 1099511627776 = (1572449984675 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P08AtanValue.lo = q11EdgeS002G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P08.a.hi = N3.frac (1572449984677) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1572449984677 : Int) * 1099511627776 = (1572449984677 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P08AtanValue.hi = q11EdgeS002G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P08_exact : edge (q11EdgeS002G012082X - pinnedEdge 8) q11EdgeS002G012082Y = q11EdgeS002G012082P08 := by
  rw [q11EdgeS002G012082P08U_exact]
  exact q11EdgeS002G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
