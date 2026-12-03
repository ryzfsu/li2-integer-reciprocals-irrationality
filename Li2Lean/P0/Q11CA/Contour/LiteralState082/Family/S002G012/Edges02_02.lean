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
def q11EdgeS002G012082P02U : Rat := ((2378895319785677699501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082P02LogArgument : Rat := ((5700525120120332601544149519131183655649001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082P02AtanArgument : Rat := ((2378895319785677699501 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082P02U_exact : q11EdgeS002G012082X - pinnedEdge 2 = q11EdgeS002G012082P02U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (16 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (2378895319785677699501 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 2) = N3.frac (2378895319785677699501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P02U = N3.frac (2378895319785677699501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2378895319785677699501 : Int) * 1256312950191206245000 = (2378895319785677699501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 2) = q11EdgeS002G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P02LogArgument_exact : q11EdgeS002G012082P02U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P02LogArgument := by
  have hBridge1 : q11EdgeS002G012082P02U = N3.frac (2378895319785677699501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378895319785677699501 : Int) * (2378895319785677699501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (5659142942498201764788524519131183655649001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082P02U * q11EdgeS002G012082P02U) = N3.frac (5659142942498201764788524519131183655649001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02U ^ 2) = (q11EdgeS002G012082P02U * q11EdgeS002G012082P02U) := pow_two q11EdgeS002G012082P02U
  have hBridge8 : (q11EdgeS002G012082P02U ^ 2) = N3.frac (5659142942498201764788524519131183655649001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5659142942498201764788524519131183655649001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P02U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P02LogArgument = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 = (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P02U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P02AtanArgument_exact : q11EdgeS002G012082P02U / q11EdgeS002G012082Y = q11EdgeS002G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P02U = N3.frac (2378895319785677699501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2378895319785677699501 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (2378895319785677699501 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P02U / q11EdgeS002G012082Y) = N3.frac (2378895319785677699501) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P02AtanArgument = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2378895319785677699501 : Int) * 203426098675000000000 = (2378895319785677699501 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P02U / q11EdgeS002G012082Y) = q11EdgeS002G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P02LogK : Int := 2
def q11EdgeS002G012082P02LogDown : Rat := ((992793730513 : Rat) / 1099511627776)
def q11EdgeS002G012082P02LogUp : Rat := ((496396865257 : Rat) / 549755813888)
def q11EdgeS002G012082P02LogY : Rat := ((-106717897263 : Rat) / 2092305358289)
theorem q11EdgeS002G012082P02LogK_exact : logRed q11EdgeS002G012082P02LogArgument = q11EdgeS002G012082P02LogK := by
  have hBridge1 : q11EdgeS002G012082P02LogArgument = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-191768809436439906337789812628390654648999 : Int) * 5700525120120332601544149519131183655649001 + (692623404453084351777425235115056562326768 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P02LogArgument.num = (5700525120120332601544149519131183655649001 : Int) ∧ q11EdgeS002G012082P02LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-191768809436439906337789812628390654648999) (692623404453084351777425235115056562326768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5700525120120332601544149519131183655649001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5700525120120332601544149519131183655649001 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5700525120120332601544149519131183655649001 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5700525120120332601544149519131183655649001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P02LogArgument / pow2z (2 : Int)) = N3.frac (5700525120120332601544149519131183655649001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6313288915272529053861221312508000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313288915272529053861221312508000099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5700525120120332601544149519131183655649001 : Int) * 3 ≤ (4 : Int) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8151580300729118410812436692638449433052997 rfl
  have hBridge42 : (q11EdgeS002G012082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6313288915272529053861221312508000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313288915272529053861221312508000099999999 rfl
  have hInt45 : (2 : Int) * 6313288915272529053861221312508000100000000 ≤ (5700525120120332601544149519131183655649001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474997529815939696910005932377550766947003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5700525120120332601544149519131183655649001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G012082P02LogDown_exact : rdn (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK) = q11EdgeS002G012082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogArgument = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5700525120120332601544149519131183655649001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK) = N3.frac (5700525120120332601544149519131183655649001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992793730513 : Int) * 6313288915272529053861221312508000100000000 ≤ (5700525120120332601544149519131183655649001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699528267268435078335787068262295918251776 rfl
  have hInt18 : (5700525120120332601544149519131183655649001 : Int) * 1099511627776 < ((992793730513 : Int)+1) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4613760648004093975525434244245704181748223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK)) = N3.frac (992793730513) 1099511627776 := root129_rdn_cert (992793730513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P02LogDown = N3.frac (992793730513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992793730513 : Int) * 1099511627776 = (992793730513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK)) = q11EdgeS002G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P02LogUp_exact : rup (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK) = q11EdgeS002G012082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogArgument = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5700525120120332601544149519131183655649001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (5700525120120332601544149519131183655649001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK) = N3.frac (5700525120120332601544149519131183655649001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992793730514 : Int)-1) * 6313288915272529053861221312508000100000000 < (5700525120120332601544149519131183655649001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1699528267268435078335787068262295918251775 rfl
  have hInt18 : (5700525120120332601544149519131183655649001 : Int) * 1099511627776 ≤ (992793730514 : Int) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4613760648004093975525434244245704181748224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK)) = N3.frac (992793730514) 1099511627776 := root129_rup_cert (992793730514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P02LogUp = N3.frac (496396865257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992793730514 : Int) * 549755813888 = (496396865257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P02LogArgument / pow2z q11EdgeS002G012082P02LogK)) = q11EdgeS002G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P02LogY_exact : logCoordinate q11EdgeS002G012082P02LogDown = q11EdgeS002G012082P02LogY := by
  have hBridge1 : q11EdgeS002G012082P02LogDown = N3.frac (992793730513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((992793730513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-106717897263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P02LogDown - (1 : Rat)) = N3.frac (-106717897263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((992793730513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2092305358289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P02LogDown + (1 : Rat)) = N3.frac (2092305358289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106717897263 : Int) * 1099511627776 * (2092305358289 : Int) = (-106717897263 : Int) * 1099511627776 * (2092305358289 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P02LogDown - (1 : Rat)) / (q11EdgeS002G012082P02LogDown + (1 : Rat))) = N3.frac (-106717897263) (2092305358289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P02LogDown = ((q11EdgeS002G012082P02LogDown - (1 : Rat)) / (q11EdgeS002G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P02LogDown = N3.frac (-106717897263) (2092305358289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt23 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106717897263 : Int) * 2092305358289 = (-106717897263 : Int) * 2092305358289 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P02LogDown = q11EdgeS002G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P02LogH0 : Rat := ((619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932 : Rat) / 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385)
def q11EdgeS002G012082P02LogH1 : Rat := ((141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489 : Rat) / 424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555)
def q11EdgeS002G012082P02LogH2 : Rat := ((6472156742264945557721621292501536578127397853044372628081702335523557349472 : Rat) / 32300640417607474054201146320126218309980570119925573917510010252848697477985)
def q11EdgeS002G012082P02LogH3 : Rat := ((211238308287815441840774582993579063152679604649975 : Rat) / 1475675932486833236903325713200465355579837029538957)
def q11EdgeS002G012082P02LogH4 : Rat := ((48257657221939593277103252 : Rat) / 433396429520161205439744579)
def q11EdgeS002G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P02LogP1 : Rat := ((11388709596236222891169 : Rat) / 4377741712324860661007521)
def q11EdgeS002G012082P02LogP2 : Rat := ((129702706267403031030958309169760241218186561 : Rat) / 19164622499829003076666567703902147475062818565441)
def q11EdgeS002G012082P02LogP3 : Rat := ((1477146455525380989768690189129070046717620545186046227982641379809 : Rat) / 83897767318460971569353626805522644960988493817988503681844182474931681761)
def q11EdgeS002G012082P02LogP4 : Rat := ((16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721 : Rat) / 367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481)
def q11EdgeS002G012082P02LogP5 : Rat := ((191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849 : Rat) / 1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601)
def q11EdgeS002G012082P02LogP6 : Rat := ((2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481 : Rat) / 7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121)
theorem q11EdgeS002G012082P02LogH6_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 6 0 = q11EdgeS002G012082P02LogH6 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P02LogH5_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 5 1 = q11EdgeS002G012082P02LogH5 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4377741712324860661007521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH6)) = q11EdgeS002G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 5 0 q11EdgeS002G012082P02LogH6 q11EdgeS002G012082P02LogH5 q11EdgeS002G012082P02LogH6_exact hBridge32
theorem q11EdgeS002G012082P02LogH4_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 4 2 = q11EdgeS002G012082P02LogH4 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH4 = N3.frac (48257657221939593277103252) (433396429520161205439744579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48155158835573467271082731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (1 : Int) * (48155158835573467271082731 : Int) = (11388709596236222891169 : Int) * 4377741712324860661007521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH5) = N3.frac (11388709596236222891169) (48155158835573467271082731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48155158835573467271082731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433396429520161205439744579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48155158835573467271082731 + (11388709596236222891169 : Int) * 9) * (433396429520161205439744579 : Int) = (48257657221939593277103252 : Int) * 9 * 48155158835573467271082731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH5)) = N3.frac (48257657221939593277103252) (433396429520161205439744579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433396429520161205439744579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433396429520161205439744579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48257657221939593277103252 : Int) * 433396429520161205439744579 = (48257657221939593277103252 : Int) * 433396429520161205439744579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH5)) = q11EdgeS002G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 4 1 q11EdgeS002G012082P02LogH5 q11EdgeS002G012082P02LogH4 q11EdgeS002G012082P02LogH5_exact hBridge32
theorem q11EdgeS002G012082P02LogH3_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 3 3 = q11EdgeS002G012082P02LogH3 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH3 = N3.frac (211238308287815441840774582993579063152679604649975) (1475675932486833236903325713200465355579837029538957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH4 = N3.frac (48257657221939593277103252) (433396429520161205439744579) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433396429520161205439744579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210810847498119033843332244742923622225691004219851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (48257657221939593277103252 : Int) * (210810847498119033843332244742923622225691004219851 : Int) = (61065827099486856777476892950777275284085775732 : Int) * 4377741712324860661007521 * 433396429520161205439744579 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH4) = N3.frac (61065827099486856777476892950777275284085775732) (210810847498119033843332244742923622225691004219851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210810847498119033843332244742923622225691004219851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1475675932486833236903325713200465355579837029538957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210810847498119033843332244742923622225691004219851 + (61065827099486856777476892950777275284085775732 : Int) * 7) * (1475675932486833236903325713200465355579837029538957 : Int) = (211238308287815441840774582993579063152679604649975 : Int) * 7 * 210810847498119033843332244742923622225691004219851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH4)) = N3.frac (211238308287815441840774582993579063152679604649975) (1475675932486833236903325713200465355579837029538957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1475675932486833236903325713200465355579837029538957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1475675932486833236903325713200465355579837029538957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211238308287815441840774582993579063152679604649975 : Int) * 1475675932486833236903325713200465355579837029538957 = (211238308287815441840774582993579063152679604649975 : Int) * 1475675932486833236903325713200465355579837029538957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH4)) = q11EdgeS002G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 3 2 q11EdgeS002G012082P02LogH4 q11EdgeS002G012082P02LogH3 q11EdgeS002G012082P02LogH4_exact hBridge32
theorem q11EdgeS002G012082P02LogH2_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 2 4 = q11EdgeS002G012082P02LogH2 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH2 = N3.frac (6472156742264945557721621292501536578127397853044372628081702335523557349472) (32300640417607474054201146320126218309980570119925573917510010252848697477985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH3 = N3.frac (211238308287815441840774582993579063152679604649975) (1475675932486833236903325713200465355579837029538957) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1475675932486833236903325713200465355579837029538957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6460128083521494810840229264025243661996114023985114783502002050569739495597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (211238308287815441840774582993579063152679604649975 : Int) * (6460128083521494810840229264025243661996114023985114783502002050569739495597 : Int) = (2405731748690149376278405695258583226256765811851568915940056990763570775 : Int) * 4377741712324860661007521 * 1475675932486833236903325713200465355579837029538957 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH3) = N3.frac (2405731748690149376278405695258583226256765811851568915940056990763570775) (6460128083521494810840229264025243661996114023985114783502002050569739495597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6460128083521494810840229264025243661996114023985114783502002050569739495597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32300640417607474054201146320126218309980570119925573917510010252848697477985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6460128083521494810840229264025243661996114023985114783502002050569739495597 + (2405731748690149376278405695258583226256765811851568915940056990763570775 : Int) * 5) * (32300640417607474054201146320126218309980570119925573917510010252848697477985 : Int) = (6472156742264945557721621292501536578127397853044372628081702335523557349472 : Int) * 5 * 6460128083521494810840229264025243661996114023985114783502002050569739495597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH3)) = N3.frac (6472156742264945557721621292501536578127397853044372628081702335523557349472) (32300640417607474054201146320126218309980570119925573917510010252848697477985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32300640417607474054201146320126218309980570119925573917510010252848697477985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32300640417607474054201146320126218309980570119925573917510010252848697477985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6472156742264945557721621292501536578127397853044372628081702335523557349472 : Int) * 32300640417607474054201146320126218309980570119925573917510010252848697477985 = (6472156742264945557721621292501536578127397853044372628081702335523557349472 : Int) * 32300640417607474054201146320126218309980570119925573917510010252848697477985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH3)) = q11EdgeS002G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 2 3 q11EdgeS002G012082P02LogH3 q11EdgeS002G012082P02LogH2 q11EdgeS002G012082P02LogH3_exact hBridge32
theorem q11EdgeS002G012082P02LogH1_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 1 5 = q11EdgeS002G012082P02LogH1 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH1 = N3.frac (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489) (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH2 = N3.frac (6472156742264945557721621292501536578127397853044372628081702335523557349472) (32300640417607474054201146320126218309980570119925573917510010252848697477985) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32300640417607474054201146320126218309980570119925573917510010252848697477985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (6472156742264945557721621292501536578127397853044372628081702335523557349472 : Int) * (141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185 : Int) = (73709513598977755825398562127635557026241323230336505332090687551243975754032726343712054355612768 : Int) * 4377741712324860661007521 * 32300640417607474054201146320126218309980570119925573917510010252848697477985 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH2) = N3.frac (73709513598977755825398562127635557026241323230336505332090687551243975754032726343712054355612768) (141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185 + (73709513598977755825398562127635557026241323230336505332090687551243975754032726343712054355612768 : Int) * 3) * (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 : Int) = (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489 : Int) * 3 * 141403860890966545807064320260200811033295655428623287468448054142962031420534933993118915101816925185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH2)) = N3.frac (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489) (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489 : Int) * 424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 = (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489 : Int) * 424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH2)) = q11EdgeS002G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 1 4 q11EdgeS002G012082P02LogH2 q11EdgeS002G012082P02LogH1 q11EdgeS002G012082P02LogH2_exact hBridge32
theorem q11EdgeS002G012082P02LogH0_exact : hsum (q11EdgeS002G012082P02LogY ^ 2) 0 6 = q11EdgeS002G012082P02LogH0 := by
  have hBridge1 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt2 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge6 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge8 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P02LogH0 = N3.frac (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932) (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P02LogH1 = N3.frac (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489) (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555) := rfl
  have hInt19 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11388709596236222891169 : Int) * (141624989431763479074540515946583717704374379398314296984444326205615763347797032172150051264883763489 : Int) * (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) = (537641958736126128601305004240274334124764846798251529276858291488087883361043284313741176739658882768150382832699060909547 : Int) * 4377741712324860661007521 * 424211582672899637421192960780602433099886966285869862405344162428886094261604801979356745305450775555 := rfl
  have hBridge23 : ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH1) = N3.frac (537641958736126128601305004240274334124764846798251529276858291488087883361043284313741176739658882768150382832699060909547) (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 + (537641958736126128601305004240274334124764846798251529276858291488087883361043284313741176739658882768150382832699060909547 : Int) * 1) * (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) = (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932 : Int) * 1 * 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH1)) = N3.frac (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932) (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932 : Int) * 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 = (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932 : Int) * 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P02LogY ^ 2) * q11EdgeS002G012082P02LogH1)) = q11EdgeS002G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 0 5 q11EdgeS002G012082P02LogH1 q11EdgeS002G012082P02LogH0 q11EdgeS002G012082P02LogH1_exact hBridge32
theorem q11EdgeS002G012082P02LogP0_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P02LogP0 := by
  have hBridge1 : q11EdgeS002G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P02LogP1_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P02LogP1 := by
  have hBridge1 : q11EdgeS002G012082P02LogP1 = N3.frac (11388709596236222891169) (4377741712324860661007521) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11388709596236222891169 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 1 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP0 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11388709596236222891169 : Int) * 4377741712324860661007521 = (11388709596236222891169 : Int) * 4377741712324860661007521 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP0 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 0 q11EdgeS002G012082P02LogP0 q11EdgeS002G012082P02LogP1 q11EdgeS002G012082P02LogP0_exact hBridge19
theorem q11EdgeS002G012082P02LogP2_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P02LogP2 := by
  have hBridge1 : q11EdgeS002G012082P02LogP2 = N3.frac (129702706267403031030958309169760241218186561) (19164622499829003076666567703902147475062818565441) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP1 = N3.frac (11388709596236222891169) (4377741712324860661007521) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19164622499829003076666567703902147475062818565441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11388709596236222891169 : Int) * (11388709596236222891169 : Int) * (19164622499829003076666567703902147475062818565441 : Int) = (129702706267403031030958309169760241218186561 : Int) * 4377741712324860661007521 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP1 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (129702706267403031030958309169760241218186561) (19164622499829003076666567703902147475062818565441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19164622499829003076666567703902147475062818565441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19164622499829003076666567703902147475062818565441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129702706267403031030958309169760241218186561 : Int) * 19164622499829003076666567703902147475062818565441 = (129702706267403031030958309169760241218186561 : Int) * 19164622499829003076666567703902147475062818565441 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP1 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 1 q11EdgeS002G012082P02LogP1 q11EdgeS002G012082P02LogP2 q11EdgeS002G012082P02LogP1_exact hBridge19
theorem q11EdgeS002G012082P02LogP3_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P02LogP3 := by
  have hBridge1 : q11EdgeS002G012082P02LogP3 = N3.frac (1477146455525380989768690189129070046717620545186046227982641379809) (83897767318460971569353626805522644960988493817988503681844182474931681761) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP2 = N3.frac (129702706267403031030958309169760241218186561) (19164622499829003076666567703902147475062818565441) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (19164622499829003076666567703902147475062818565441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83897767318460971569353626805522644960988493817988503681844182474931681761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129702706267403031030958309169760241218186561 : Int) * (11388709596236222891169 : Int) * (83897767318460971569353626805522644960988493817988503681844182474931681761 : Int) = (1477146455525380989768690189129070046717620545186046227982641379809 : Int) * 19164622499829003076666567703902147475062818565441 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP2 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (1477146455525380989768690189129070046717620545186046227982641379809) (83897767318460971569353626805522644960988493817988503681844182474931681761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83897767318460971569353626805522644960988493817988503681844182474931681761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83897767318460971569353626805522644960988493817988503681844182474931681761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1477146455525380989768690189129070046717620545186046227982641379809 : Int) * 83897767318460971569353626805522644960988493817988503681844182474931681761 = (1477146455525380989768690189129070046717620545186046227982641379809 : Int) * 83897767318460971569353626805522644960988493817988503681844182474931681761 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP2 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 2 q11EdgeS002G012082P02LogP2 q11EdgeS002G012082P02LogP3 q11EdgeS002G012082P02LogP2_exact hBridge19
theorem q11EdgeS002G012082P02LogP4_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P02LogP4 := by
  have hBridge1 : q11EdgeS002G012082P02LogP4 = N3.frac (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721) (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP3 = N3.frac (1477146455525380989768690189129070046717620545186046227982641379809) (83897767318460971569353626805522644960988493817988503681844182474931681761) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (83897767318460971569353626805522644960988493817988503681844182474931681761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1477146455525380989768690189129070046717620545186046227982641379809 : Int) * (11388709596236222891169 : Int) * (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 : Int) = (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721 : Int) * 83897767318460971569353626805522644960988493817988503681844182474931681761 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP3 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721) (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721 : Int) * 367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 = (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721 : Int) * 367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP3 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 3 q11EdgeS002G012082P02LogP3 q11EdgeS002G012082P02LogP4 q11EdgeS002G012082P02LogP3_exact hBridge19
theorem q11EdgeS002G012082P02LogP5_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P02LogP5 := by
  have hBridge1 : q11EdgeS002G012082P02LogP5 = N3.frac (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849) (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP4 = N3.frac (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721) (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16822792013088229506138905949548685728639447745787030505645633448627585404247777401006721 : Int) * (11388709596236222891169 : Int) * (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 : Int) = (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849 : Int) * 367282755560952067031335896779742366320248455658761785632332608163537743949441386995114065199524481 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP4 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849) (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849 : Int) * 1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 = (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849 : Int) * 1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP4 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 4 q11EdgeS002G012082P02LogP4 q11EdgeS002G012082P02LogP5 q11EdgeS002G012082P02LogP4_exact hBridge19
theorem q11EdgeS002G012082P02LogP6_exact : (q11EdgeS002G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P02LogP6 := by
  have hBridge1 : q11EdgeS002G012082P02LogP6 = N3.frac (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481) (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121) := rfl
  have hBridge2 : q11EdgeS002G012082P02LogP5 = N3.frac (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849) (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601) := rfl
  have hBridge3 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hInt4 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge8 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge10 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge9.trans hBridge8
  have hInt11 : (1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191589892834944005538080962358790154424461296360128702623284469917270366433881421907876059104502864325820546849 : Int) * (11388709596236222891169 : Int) * (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 : Int) = (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481 : Int) * 1607869039236795541023893814305294641290773168353124400560893887372340320623446820091507430354079230701556344667707564621601 * 4377741712324860661007521 := rfl
  have hBridge15 : (q11EdgeS002G012082P02LogP5 * (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481) (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481 : Int) * 7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 = (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481 : Int) * 7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 := rfl
  have hBridge19 : (q11EdgeS002G012082P02LogP5 * (q11EdgeS002G012082P02LogY ^ 2)) = q11EdgeS002G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02LogY ^ 2) 5 q11EdgeS002G012082P02LogP5 q11EdgeS002G012082P02LogP6 q11EdgeS002G012082P02LogP5_exact hBridge19
def q11EdgeS002G012082P02LogPositive : QI := ⟨((1411988318437 : Rat) / 1099511627776), ((1411988318439 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P02LogPositive_exact : logPos q11EdgeS002G012082P02LogArgument q11EdgeS002G012082P02LogK = q11EdgeS002G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P02LogArgument q11EdgeS002G012082P02LogK q11EdgeS002G012082P02LogDown q11EdgeS002G012082P02LogUp q11EdgeS002G012082P02LogY q11EdgeS002G012082P02LogH0 q11EdgeS002G012082P02LogP6 q11EdgeS002G012082P02LogPositive
    q11EdgeS002G012082P02LogDown_exact q11EdgeS002G012082P02LogUp_exact q11EdgeS002G012082P02LogY_exact q11EdgeS002G012082P02LogH0_exact q11EdgeS002G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02LogDown = N3.frac (992793730513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P02LogUp = N3.frac (496396865257) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082P02LogY = N3.frac (-106717897263) (2092305358289) := rfl
  have hBridge7 : q11EdgeS002G012082P02LogH0 = N3.frac (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932) (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385) := rfl
  have hBridge8 : q11EdgeS002G012082P02LogP6 = N3.frac (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481) (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (992793730513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992793730512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2092305358289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092305358288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106717897263 : Int) * 1 < (0 : Int) * 2092305358289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106717897262 rfl
  have hBridge16 : q11EdgeS002G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P02LogY) = N3.frac (106717897263) (2092305358289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106717897263) (2092305358289))
  have hInt18 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106717897263 : Int) * (619567222064902409422800423511778711231072434662751145745221004929839111323388069019544101863060162702867343079900111440225932 : Int) * (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) = (-66118911151844562046903578726082890175548132335650756824574034777332186805328547918707660601719661338112661514318554092980281976684424116 : Int) * 2092305358289 * 619029580106166283294199118507538436896947669815952894215944146638351023440027025735230360686320503820099192697067412379316385 := rfl
  have hBridge22 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0) = N3.frac (-66118911151844562046903578726082890175548132335650756824574034777332186805328547918707660601719661338112661514318554092980281976684424116) (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66118911151844562046903578726082890175548132335650756824574034777332186805328547918707660601719661338112661514318554092980281976684424116 : Int) * (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) = (-132237822303689124093807157452165780351096264671301513649148069554664373610657095837415321203439322676225323028637108185960563953368848232 : Int) * 1 * 1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) = N3.frac (-132237822303689124093807157452165780351096264671301513649148069554664373610657095837415321203439322676225323028637108185960563953368848232) (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14727392941981711177332319448911171907903948244567434279186221549833450678141284081075148374006418250521791394513431193495711173464400035439920610072920223981969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106717897263 : Int) * (2181961651071196358398449150140899259100575495166315852002361553935203640474576861412012224063710116410742124190660942598935392876481 : Int) * (14727392941981711177332319448911171907903948244567434279186221549833450678141284081075148374006418250521791394513431193495711173464400035439920610072920223981969 : Int) = (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 2092305358289 * 7038835361022617884055900257566045354201765198176739619529829545936348904271973502129963972443671705440220103685844302813519903986831344331780061121 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) = N3.frac (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503) (14727392941981711177332319448911171907903948244567434279186221549833450678141284081075148374006418250521791394513431193495711173464400035439920610072920223981969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2092305358289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106717897263 : Int) * (-106717897263 : Int) * (4377741712324860661007521 : Int) = (11388709596236222891169 : Int) * 2092305358289 * 2092305358289 := rfl
  have hBridge37 : (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) = N3.frac (11388709596236222891169) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P02LogY ^ 2) = (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogY) := pow_two q11EdgeS002G012082P02LogY
  have hBridge39 : (q11EdgeS002G012082P02LogY ^ 2) = N3.frac (11388709596236222891169) (4377741712324860661007521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4377741712324860661007521 - (11388709596236222891169 : Int) * 1) * (4377741712324860661007521 : Int) = (4366353002728624438116352 : Int) * 1 * 4377741712324860661007521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2)) = N3.frac (4366353002728624438116352) (4377741712324860661007521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14727392941981711177332319448911171907903948244567434279186221549833450678141284081075148374006418250521791394513431193495711173464400035439920610072920223981969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4377741712324860661007521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14689079580356542225679250951475819402078549822465028396106408658474236781141717951484371076730033135573621446627920428206790071416023489109045421208595519766528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4366353002728624438116352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 4377741712324860661007521 * (14689079580356542225679250951475819402078549822465028396106408658474236781141717951484371076730033135573621446627920428206790071416023489109045421208595519766528 : Int) = (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 14727392941981711177332319448911171907903948244567434279186221549833450678141284081075148374006418250521791394513431193495711173464400035439920610072920223981969 * (4366353002728624438116352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))) = N3.frac (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503) (14689079580356542225679250951475819402078549822465028396106408658474236781141717951484371076730033135573621446627920428206790071416023489109045421208595519766528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14689079580356542225679250951475819402078549822465028396106408658474236781141717951484371076730033135573621446627920428206790071416023489109045421208595519766528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * (7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 : Int) = (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 1 * 14689079580356542225679250951475819402078549822465028396106408658474236781141717951484371076730033135573621446627920428206790071416023489109045421208595519766528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2)))) = N3.frac (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503) (7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G012082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((496396865257 : Int) * 1099511627776 - (992793730513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992793730513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (992793730513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (992793730513 : Int) = (1 : Int) * 1099511627776 * (992793730513 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) / q11EdgeS002G012082P02LogDown) = N3.frac (1) (992793730513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-132237822303689124093807157452165780351096264671301513649148069554664373610657095837415321203439322676225323028637108185960563953368848232 : Int) * 7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 - (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265) * (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) = (-288698506245003725466678784676683977906791216564241035631562249244039906941338313947572482373064388677933972486112376008859613958843355442579531639659274606773487 : Int) * 1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 * 7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) = N3.frac (-288698506245003725466678784676683977906791216564241035631562249244039906941338313947572482373064388677933972486112376008859613958843355442579531639659274606773487) (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-288698506245003725466678784676683977906791216564241035631562249244039906941338313947572482373064388677933972486112376008859613958843355442579531639659274606773487 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) * (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Int) = (346303340985369204176013883078643457936399022801121033984423011901505517898743351388871399461476915847787767908022904208732872047968141358730854189454004760363107280023837787201 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogK : Rat) * L2.lo)) = N3.frac (346303340985369204176013883078643457936399022801121033984423011901505517898743351388871399461476915847787767908022904208732872047968141358730854189454004760363107280023837787201) (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-132237822303689124093807157452165780351096264671301513649148069554664373610657095837415321203439322676225323028637108185960563953368848232 : Int) * 7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 + (232854359310821786874065423623266149107128033477334248192196333146238095463149482059564109641731152569735348318965341496339927470166841406971503 : Int) * 1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265) * (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) = (-288698506245003546168822115343908084876415026649306223142976471696668798950161791344238975747963202813569548353124897312641408355530403260835379611191391238716177 : Int) * 1295198907395521472026080761844223180159107111664750991020437533468567393006835583384794183465742521686399634575557284497891682890313265265 * 7344539790178271112839625475737909701039274911232514198053204329237118390570858975742185538365016567786810723313960214103395035708011744554522710604297759883264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) = N3.frac (-288698506245003546168822115343908084876415026649306223142976471696668798950161791344238975747963202813569548353124897312641408355530403260835379611191391238716177) (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992793730513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-288698506245003546168822115343908084876415026649306223142976471696668798950161791344238975747963202813569548353124897312641408355530403260835379611191391238716177 : Int) * 992793730513 + (1 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) * (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) = (-288698506242155373650893822347188573462053066608188280808941975377991618086746289317007570725198775548711237662821072827015363234049180830645658917683219578714897 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 * 992793730513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) / q11EdgeS002G012082P02LogDown)) = N3.frac (-288698506242155373650893822347188573462053066608188280808941975377991618086746289317007570725198775548711237662821072827015363234049180830645658917683219578714897) (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-288698506242155373650893822347188573462053066608188280808941975377991618086746289317007570725198775548711237662821072827015363234049180830645658917683219578714897 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640) * (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Int) = (346303340985640844173633536586632642621307380571313270435802837068941862502004630682320562212541709867538765230852376363258637942070802870799935200222058203448355510687643679679 : Int) * 2827647819218634378443255808159095234900120840824517966250483666756290580369780705660741432270531378597922128475874682429807088747584521653491243582654637555056640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) / q11EdgeS002G012082P02LogDown)) + ((q11EdgeS002G012082P02LogK : Rat) * L2.hi)) = N3.frac (346303340985640844173633536586632642621307380571313270435802837068941862502004630682320562212541709867538765230852376363258637942070802870799935200222058203448355510687643679679) (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411988318437 : Int) * 269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 ≤ (346303340985369204176013883078643457936399022801121033984423011901505517898743351388871399461476915847787767908022904208732872047968141358730854189454004760363107280023837787201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164859201622031748820236162843834089750992133006940156001201582481185678280473255463134654146056778397528624413784294976975027077447785891259441108392428708325733487949408894976 rfl
  have hInt115 : (346303340985369204176013883078643457936399022801121033984423011901505517898743351388871399461476915847787767908022904208732872047968141358730854189454004760363107280023837787201 : Int) * 1099511627776 < ((1411988318437 : Int)+1) * 269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104806308481063723367116571546338414187694318029943957906658569454037956474640413518488178368756776232552755331305682519153731233593523623119225157348408155674266512050591105023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogK : Rat) * L2.lo))) = N3.frac (1411988318437) 1099511627776 := root129_rdn_cert (1411988318437 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411988318439 : Int)-1) * 269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 < (346303340985640844173633536586632642621307380571313270435802837068941862502004630682320562212541709867538765230852376363258637942070802870799935200222058203448355510687643679679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193865027470790270531180501960339699103349315064569493187568434141044157697811696409109771533812584391098339358184981038767666755427208286874600028274245474510867333735623163903 rfl
  have hInt119 : (346303340985640844173633536586632642621307380571313270435802837068941862502004630682320562212541709867538765230852376363258637942070802870799935200222058203448355510687643679679 : Int) * 1099511627776 ≤ (1411988318439 : Int) * 269665510103095472187352734390172503938686451036884113907860151935223634755113668981622832514813554630081379745089977496128758311041309514378666265740836864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75800482632305201656172232429832804835337135972314620720291717794179477057301972572513060981000970238983040386904996457361091555614101227504066237466591389489132666264376836096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) / q11EdgeS002G012082P02LogDown)) + ((q11EdgeS002G012082P02LogK : Rat) * L2.hi))) = N3.frac (1411988318439) 1099511627776 := root129_rup_cert (1411988318439 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P02LogPositive.lo = N3.frac (1411988318437) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082P02LogPositive.hi = N3.frac (1411988318439) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411988318437 : Int) * 1099511627776 = (1411988318437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogK : Rat) * L2.lo))) = q11EdgeS002G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411988318439 : Int) * 1099511627776 = (1411988318439 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P02LogY * q11EdgeS002G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P02LogY) * q11EdgeS002G012082P02LogP6) / ((1 : Rat) - (q11EdgeS002G012082P02LogY ^ 2))))) + ((q11EdgeS002G012082P02LogUp - q11EdgeS002G012082P02LogDown) / q11EdgeS002G012082P02LogDown)) + ((q11EdgeS002G012082P02LogK : Rat) * L2.hi))) = q11EdgeS002G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P02LogValue : QI := ⟨((1411988318437 : Rat) / 1099511627776), ((1411988318439 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P02LogValue_exact : logI q11EdgeS002G012082P02LogArgument = q11EdgeS002G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P02LogArgument q11EdgeS002G012082P02LogK q11EdgeS002G012082P02LogPositive q11EdgeS002G012082P02LogValue q11EdgeS002G012082P02LogK_exact q11EdgeS002G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02LogArgument = N3.frac (5700525120120332601544149519131183655649001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (5700525120120332601544149519131183655649001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5700525120120332601544149519131183655649000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P02LogPositive.lo = N3.frac (1411988318437) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082P02LogPositive.hi = N3.frac (1411988318439) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P02LogValue.lo = N3.frac (1411988318437) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082P02LogValue.hi = N3.frac (1411988318439) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1411988318437 : Int) * 1099511627776 = (1411988318437 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082P02LogPositive.lo = q11EdgeS002G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1411988318439 : Int) * 1099511627776 = (1411988318439 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P02LogPositive.hi = q11EdgeS002G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P02AtanMagnitude : Rat := ((2378895319785677699501 : Rat) / 203426098675000000000)
def q11EdgeS002G012082P02AtanReduced : Rat := ((203426098675000000000 : Rat) / 2378895319785677699501)
def q11EdgeS002G012082P02AtanRatio : Rat := ((203426098675000000000 : Rat) / 2378895319785677699501)
def q11EdgeS002G012082P02AtanDown : Rat := ((23505590917 : Rat) / 274877906944)
def q11EdgeS002G012082P02AtanUp : Rat := ((94022363669 : Rat) / 1099511627776)
def q11EdgeS002G012082P02AtanIndex : Nat := 0
theorem q11EdgeS002G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P02AtanArgument = q11EdgeS002G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P02AtanArgument = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (2378895319785677699501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378895319785677699501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P02AtanMagnitude = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378895319785677699501 : Int) * 203426098675000000000 = (2378895319785677699501 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082P02AtanArgument = q11EdgeS002G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P02AtanMagnitude = q11EdgeS002G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P02AtanMagnitude = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (2378895319785677699501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175469221110677699500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (2378895319785677699501 : Int) = (203426098675000000000 : Int) * 1 * (2378895319785677699501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P02AtanMagnitude) = N3.frac (203426098675000000000) (2378895319785677699501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P02AtanReduced = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hInt14 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 2378895319785677699501 = (203426098675000000000 : Int) * 2378895319785677699501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P02AtanMagnitude) = q11EdgeS002G012082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P02AtanIndex_exact : atIdx q11EdgeS002G012082P02AtanReduced = q11EdgeS002G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P02AtanReduced = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2378895319785677699501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378895319785677699500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 2378895319785677699501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751486530385677699500 rfl
  have hBridge13 : q11EdgeS002G012082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P02AtanIndex]
theorem q11EdgeS002G012082P02AtanRatio_exact : (q11EdgeS002G012082P02AtanReduced - (q11EdgeS002G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P02AtanReduced * ((q11EdgeS002G012082P02AtanIndex : Rat) / 4)) = q11EdgeS002G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P02AtanReduced = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 2378895319785677699501) * (2378895319785677699501 : Int) = (203426098675000000000 : Int) * 2378895319785677699501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P02AtanReduced - ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (2378895319785677699501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2378895319785677699501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P02AtanReduced * ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P02AtanReduced * ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (2378895319785677699501 : Int) = (203426098675000000000 : Int) * 2378895319785677699501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P02AtanReduced - ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P02AtanReduced * ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (2378895319785677699501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P02AtanRatio = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hInt35 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2378895319785677699501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 2378895319785677699501 = (203426098675000000000 : Int) * 2378895319785677699501 := rfl
  have hBridge38 : ((q11EdgeS002G012082P02AtanReduced - ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P02AtanReduced * ((q11EdgeS002G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P02AtanDown_exact : rdn q11EdgeS002G012082P02AtanRatio = q11EdgeS002G012082P02AtanDown := by
  have hBridge1 : q11EdgeS002G012082P02AtanRatio = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hInt2 : 0 < (2378895319785677699501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94022363668 : Int) * 2378895319785677699501 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278302316479355870332 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((94022363668 : Int)+1) * 2378895319785677699501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100593003306321829168 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P02AtanRatio) = N3.frac (94022363668) 1099511627776 := root129_rdn_cert (94022363668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94022363668 : Int) * 274877906944 = (23505590917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P02AtanRatio) = q11EdgeS002G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P02AtanUp_exact : rup q11EdgeS002G012082P02AtanRatio = q11EdgeS002G012082P02AtanUp := by
  have hBridge1 : q11EdgeS002G012082P02AtanRatio = N3.frac (203426098675000000000) (2378895319785677699501) := rfl
  have hInt2 : 0 < (2378895319785677699501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94022363669 : Int)-1) * 2378895319785677699501 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278302316479355870331 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (94022363669 : Int) * 2378895319785677699501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100593003306321829169 rfl
  have hBridge5 : (rup q11EdgeS002G012082P02AtanRatio) = N3.frac (94022363669) 1099511627776 := root129_rup_cert (94022363669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P02AtanUp = N3.frac (94022363669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94022363669 : Int) * 1099511627776 = (94022363669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P02AtanRatio) = q11EdgeS002G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P02AtanH0 : Rat := ((8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G012082P02AtanH1 : Rat := ((37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G012082P02AtanH2 : Rat := ((297379341965717245553529549679844449086814933923114043287328283005091053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G012082P02AtanH3 : Rat := ((561994823433954695299581969758542382472079136719 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G012082P02AtanH4 : Rat := ((826163885745841381502495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P02AtanP1 : Rat := ((552512804357352900889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G012082P02AtanP2 : Rat := ((305270398978826522703132061285783456990321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G012082P02AtanP3 : Rat := ((168665804227079441318903235940364923025072506180661974545295369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G012082P02AtanP4 : Rat := ((93190016492691929275183681937648119919005581745455727495414707852500652839487683041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G012082P02AtanP5 : Rat := ((51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G012082P02AtanP6 : Rat := ((28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G012082P02AtanH6_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 6 0 = q11EdgeS002G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P02AtanH5_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 5 1 = q11EdgeS002G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-552512804357352900889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH6)) = q11EdgeS002G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 5 0 q11EdgeS002G012082P02AtanH6 q11EdgeS002G012082P02AtanH5 q11EdgeS002G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4497ccfe7136c07c : q11EdgeS002G012082P02AtanH4 = N3.frac (826163885745841381502495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanH4_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 4 2 = q11EdgeS002G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH4 = N3.frac (826163885745841381502495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4497ccfe7136c07c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-552512804357352900889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-552512804357352900889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH5) = N3.frac (-552512804357352900889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-552512804357352900889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826163885745841381502495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH5)) = N3.frac (826163885745841381502495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826163885745841381502495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826163885745841381502495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH5)) = q11EdgeS002G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 4 1 q11EdgeS002G012082P02AtanH5 q11EdgeS002G012082P02AtanH4 q11EdgeS002G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44902f3718226ac2 : q11EdgeS002G012082P02AtanH3 = N3.frac (561994823433954695299581969758542382472079136719) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanH3_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 3 3 = q11EdgeS002G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH3 = N3.frac (561994823433954695299581969758542382472079136719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_44902f3718226ac2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH4 = N3.frac (826163885745841381502495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4497ccfe7136c07c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-552512804357352900889 : Int) * (826163885745841381502495 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-456466125372202514214182020493955933641218055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH4) = N3.frac (-456466125372202514214182020493955933641218055) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-456466125372202514214182020493955933641218055 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561994823433954695299581969758542382472079136719 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH4)) = N3.frac (561994823433954695299581969758542382472079136719) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561994823433954695299581969758542382472079136719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561994823433954695299581969758542382472079136719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH4)) = q11EdgeS002G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 3 2 q11EdgeS002G012082P02AtanH4 q11EdgeS002G012082P02AtanH3 q11EdgeS002G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2655510397639e7f : q11EdgeS002G012082P02AtanH2 = N3.frac (297379341965717245553529549679844449086814933923114043287328283005091053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanH2_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 2 4 = q11EdgeS002G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH2 = N3.frac (297379341965717245553529549679844449086814933923114043287328283005091053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2655510397639e7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH3 = N3.frac (561994823433954695299581969758542382472079136719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_44902f3718226ac2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-552512804357352900889 : Int) * (561994823433954695299581969758542382472079136719 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-310509335929809697947662721005843164494744686803164876629709487643191 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH3) = N3.frac (-310509335929809697947662721005843164494744686803164876629709487643191) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-310509335929809697947662721005843164494744686803164876629709487643191 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297379341965717245553529549679844449086814933923114043287328283005091053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH3)) = N3.frac (297379341965717245553529549679844449086814933923114043287328283005091053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297379341965717245553529549679844449086814933923114043287328283005091053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297379341965717245553529549679844449086814933923114043287328283005091053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH3)) = q11EdgeS002G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 2 3 q11EdgeS002G012082P02AtanH3 q11EdgeS002G012082P02AtanH2 q11EdgeS002G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c49c9cac8cb913e4 : q11EdgeS002G012082P02AtanH1 = N3.frac (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanH1_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 1 5 = q11EdgeS002G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH1 = N3.frac (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c49c9cac8cb913e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH2 = N3.frac (297379341965717245553529549679844449086814933923114043287328283005091053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2655510397639e7f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-552512804357352900889 : Int) * (297379341965717245553529549679844449086814933923114043287328283005091053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-164305894187422677727848136876556679959665613666391844107370783968749083634667458145129646117 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH2) = N3.frac (-164305894187422677727848136876556679959665613666391844107370783968749083634667458145129646117) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-164305894187422677727848136876556679959665613666391844107370783968749083634667458145129646117 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH2)) = N3.frac (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH2)) = q11EdgeS002G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 1 4 q11EdgeS002G012082P02AtanH2 q11EdgeS002G012082P02AtanH1 q11EdgeS002G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8d5bddcd89bbdc53 : q11EdgeS002G012082P02AtanH0 = N3.frac (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanH0_exact : hsum (-q11EdgeS002G012082P02AtanDown ^ 2) 0 6 = q11EdgeS002G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge8 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (-552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P02AtanH0 = N3.frac (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8d5bddcd89bbdc53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P02AtanH1 = N3.frac (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c49c9cac8cb913e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-552512804357352900889 : Int) * (37480118948473880196513028184928751736271470301280110067648504720100217335991794872124053862363 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-20708245627868464300037401632655795166393326344101303795876763172141213433849258357606117920796576644641902786340707 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH1) = N3.frac (-20708245627868464300037401632655795166393326344101303795876763172141213433849258357606117920796576644641902786340707) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-20708245627868464300037401632655795166393326344101303795876763172141213433849258357606117920796576644641902786340707 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH1)) = N3.frac (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P02AtanDown ^ 2)) * q11EdgeS002G012082P02AtanH1)) = q11EdgeS002G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P02AtanDown ^ 2) 0 5 q11EdgeS002G012082P02AtanH1 q11EdgeS002G012082P02AtanH0 q11EdgeS002G012082P02AtanH1_exact hBridge33
theorem q11EdgeS002G012082P02AtanP0_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e0466e5b6c39064 : q11EdgeS002G012082P02AtanP1 = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP1_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP1 = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e0466e5b6c39064
  have hBridge2 : q11EdgeS002G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP0 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552512804357352900889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (552512804357352900889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP0 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 0 q11EdgeS002G012082P02AtanP0 q11EdgeS002G012082P02AtanP1 q11EdgeS002G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1268a7e0d33c5414 : q11EdgeS002G012082P02AtanP2 = N3.frac (305270398978826522703132061285783456990321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP2_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP2 = N3.frac (305270398978826522703132061285783456990321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1268a7e0d33c5414
  have hBridge2 : q11EdgeS002G012082P02AtanP1 = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e0466e5b6c39064
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552512804357352900889 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (305270398978826522703132061285783456990321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP1 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (305270398978826522703132061285783456990321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305270398978826522703132061285783456990321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (305270398978826522703132061285783456990321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP1 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 1 q11EdgeS002G012082P02AtanP1 q11EdgeS002G012082P02AtanP2 q11EdgeS002G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_900145af1363aa72 : q11EdgeS002G012082P02AtanP3 = N3.frac (168665804227079441318903235940364923025072506180661974545295369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP3_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP3 = N3.frac (168665804227079441318903235940364923025072506180661974545295369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_900145af1363aa72
  have hBridge2 : q11EdgeS002G012082P02AtanP2 = N3.frac (305270398978826522703132061285783456990321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1268a7e0d33c5414
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305270398978826522703132061285783456990321 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (168665804227079441318903235940364923025072506180661974545295369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP2 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (168665804227079441318903235940364923025072506180661974545295369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168665804227079441318903235940364923025072506180661974545295369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (168665804227079441318903235940364923025072506180661974545295369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP2 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 2 q11EdgeS002G012082P02AtanP2 q11EdgeS002G012082P02AtanP3 q11EdgeS002G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b56e90f206105cb1 : q11EdgeS002G012082P02AtanP4 = N3.frac (93190016492691929275183681937648119919005581745455727495414707852500652839487683041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP4_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP4 = N3.frac (93190016492691929275183681937648119919005581745455727495414707852500652839487683041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b56e90f206105cb1
  have hBridge2 : q11EdgeS002G012082P02AtanP3 = N3.frac (168665804227079441318903235940364923025072506180661974545295369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_900145af1363aa72
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168665804227079441318903235940364923025072506180661974545295369 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (93190016492691929275183681937648119919005581745455727495414707852500652839487683041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP3 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (93190016492691929275183681937648119919005581745455727495414707852500652839487683041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93190016492691929275183681937648119919005581745455727495414707852500652839487683041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (93190016492691929275183681937648119919005581745455727495414707852500652839487683041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP3 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 3 q11EdgeS002G012082P02AtanP3 q11EdgeS002G012082P02AtanP4 q11EdgeS002G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3ebb585a415bd3c : q11EdgeS002G012082P02AtanP5 = N3.frac (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP5_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP5 = N3.frac (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3ebb585a415bd3c
  have hBridge2 : q11EdgeS002G012082P02AtanP4 = N3.frac (93190016492691929275183681937648119919005581745455727495414707852500652839487683041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b56e90f206105cb1
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93190016492691929275183681937648119919005581745455727495414707852500652839487683041 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP4 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP4 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 4 q11EdgeS002G012082P02AtanP4 q11EdgeS002G012082P02AtanP5 q11EdgeS002G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8854911652c7ad8b : q11EdgeS002G012082P02AtanP6 = N3.frac (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanP6_exact : (q11EdgeS002G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P02AtanP6 = N3.frac (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8854911652c7ad8b
  have hBridge2 : q11EdgeS002G012082P02AtanP5 = N3.frac (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3ebb585a415bd3c
  have hBridge3 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23505590917 : Int) * (23505590917 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (552512804357352900889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P02AtanDown ^ 2) = (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanDown) := pow_two q11EdgeS002G012082P02AtanDown
  have hBridge10 : (q11EdgeS002G012082P02AtanDown ^ 2) = N3.frac (552512804357352900889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51488677350485186079558638117499027800512494937006546617273105592232278409343457505403395387286719123449 : Int) * (552512804357352900889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P02AtanP5 * (q11EdgeS002G012082P02AtanDown ^ 2)) = N3.frac (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P02AtanP5 * (q11EdgeS002G012082P02AtanDown ^ 2)) = q11EdgeS002G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P02AtanDown ^ 2) 5 q11EdgeS002G012082P02AtanP5 q11EdgeS002G012082P02AtanP6 q11EdgeS002G012082P02AtanP5_exact hBridge19
def q11EdgeS002G012082P02AtanSeries : QI := ⟨((196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Rat) / (45045 * 2 ^ 494)), ((196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G012082P02AtanShifted : QI := ⟨((196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Rat) / (45045 * 2 ^ 494)), ((196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G012082P02AtanPositive : QI := ⟨((65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G012082P02AtanValue : QI := ⟨((1633314640043 : Rat) / 1099511627776), ((1633314640045 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4eedc83f0166e946 : q11EdgeS002G012082P02AtanSeries.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ad0cf23ef5a1e51 : q11EdgeS002G012082P02AtanSeries.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanSeries_exact : atser q11EdgeS002G012082P02AtanRatio = q11EdgeS002G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P02AtanRatio q11EdgeS002G012082P02AtanDown q11EdgeS002G012082P02AtanUp q11EdgeS002G012082P02AtanH0 q11EdgeS002G012082P02AtanP6 q11EdgeS002G012082P02AtanSeries
    q11EdgeS002G012082P02AtanDown_exact q11EdgeS002G012082P02AtanUp_exact q11EdgeS002G012082P02AtanH0_exact q11EdgeS002G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02AtanDown = N3.frac (23505590917) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G012082P02AtanUp = N3.frac (94022363669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P02AtanH0 = N3.frac (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8d5bddcd89bbdc53
  have hBridge7 : q11EdgeS002G012082P02AtanP6 = N3.frac (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8854911652c7ad8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23505590917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23505590917 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23505590917 : Int) * (8512288721278810940109142220054695569496187709416071990231675527184822907706015414676795917902717966817543471364479133 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (200086376449772763058389684356378867421549732088577457147407784997486759919628045237488882618516805130439157216757550305080834961 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) = N3.frac (200086376449772763058389684356378867421549732088577457147407784997486759919628045237488882618516805130439157216757550305080834961) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23505590917 : Int) * (28448153515567489135412342045871909793401558832831687704496493156218891081401226540046042278039453868654379850543851452846161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) = N3.frac (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat)) = N3.frac (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((200086376449772763058389684356378867421549732088577457147407784997486759919628045237488882618516805130439157216757550305080834961 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) - ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat))) = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((200086376449772763058389684356378867421549732088577457147407784997486759919628045237488882618516805130439157216757550305080834961 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (668690658880944790721844530243143960185223027834649639896593349591171428266796978192365588132482175422682902027211372220217975799919637 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (196535289147653321190000966126752662611635100493493904255836895482358969944240118714104968580156477466121369823932060173408585194922946397858440909320253 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) + ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat))) = N3.frac (196535289147653321190000966126752662611635100493493904255836895482358969944240118714104968580156477466121369823932060173408585194922946397858440909320253) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94022363669 : Int) * 274877906944 - (23505590917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G012082P02AtanUp - q11EdgeS002G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((196535289147653321190000966126752662611635100493493904255836895482358969944240118714104968580156477466121369823932060173408585194922946397858440909320253 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) + ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P02AtanUp - q11EdgeS002G012082P02AtanDown)) = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P02AtanSeries.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eedc83f0166e946
  have hBridge52 : q11EdgeS002G012082P02AtanSeries.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ad0cf23ef5a1e51
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) - ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat))) = q11EdgeS002G012082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanH0) + ((q11EdgeS002G012082P02AtanDown * q11EdgeS002G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P02AtanUp - q11EdgeS002G012082P02AtanDown)) = q11EdgeS002G012082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f512fd71a3de0c3c : q11EdgeS002G012082P02AtanShifted.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd890fcc5c056d80 : q11EdgeS002G012082P02AtanShifted.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanShifted_exact : atanS q11EdgeS002G012082P02AtanReduced = q11EdgeS002G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P02AtanReduced q11EdgeS002G012082P02AtanRatio q11EdgeS002G012082P02AtanIndex q11EdgeS002G012082P02AtanSeries q11EdgeS002G012082P02AtanShifted
    q11EdgeS002G012082P02AtanIndex_exact q11EdgeS002G012082P02AtanRatio_exact q11EdgeS002G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02AtanSeries.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eedc83f0166e946
  have hBridge5 : q11EdgeS002G012082P02AtanSeries.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ad0cf23ef5a1e51
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P02AtanSeries.lo) = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P02AtanSeries.hi) = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P02AtanShifted.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f512fd71a3de0c3c
  have hBridge17 : q11EdgeS002G012082P02AtanShifted.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd890fcc5c056d80
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P02AtanSeries.lo) = q11EdgeS002G012082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P02AtanSeries.hi) = q11EdgeS002G012082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b61e031e2534c9c7 : q11EdgeS002G012082P02AtanPositive.lo = N3.frac (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68df2e8389891650 : q11EdgeS002G012082P02AtanPositive.hi = N3.frac (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P02AtanPositive_exact : atanP q11EdgeS002G012082P02AtanMagnitude = q11EdgeS002G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P02AtanMagnitude q11EdgeS002G012082P02AtanReduced q11EdgeS002G012082P02AtanShifted q11EdgeS002G012082P02AtanPositive
    q11EdgeS002G012082P02AtanReduced_exact q11EdgeS002G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02AtanMagnitude = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (2378895319785677699501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175469221110677699500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P02AtanShifted.lo = N3.frac (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f512fd71a3de0c3c
  have hBridge24 : q11EdgeS002G012082P02AtanShifted.hi = N3.frac (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd890fcc5c056d80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (196535289149748710011498285319379497230919271005491329861735150971983272409654000105021321185355087122403064531815871231696857833963974630201541528809533 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P02AtanShifted.hi) = N3.frac (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (196535289147648687163734921179352960229040515505849820660254001360354486552327451896107079677097604372595611722456380980897536620113460287286147466235843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P02AtanShifted.lo) = N3.frac (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P02AtanPositive.lo = N3.frac (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b61e031e2534c9c7
  have hBridge46 : q11EdgeS002G012082P02AtanPositive.hi = N3.frac (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68df2e8389891650
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P02AtanShifted.hi) = q11EdgeS002G012082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P02AtanShifted.lo) = q11EdgeS002G012082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P02AtanValue_exact : atanI q11EdgeS002G012082P02AtanArgument = q11EdgeS002G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P02AtanArgument q11EdgeS002G012082P02AtanMagnitude q11EdgeS002G012082P02AtanPositive q11EdgeS002G012082P02AtanValue
    q11EdgeS002G012082P02AtanMagnitude_exact q11EdgeS002G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02AtanArgument = N3.frac (2378895319785677699501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (2378895319785677699501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378895319785677699501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P02AtanPositive.lo = N3.frac (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b61e031e2534c9c7
  have hBridge10 : q11EdgeS002G012082P02AtanPositive.hi = N3.frac (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68df2e8389891650
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633314640043 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14345733973041153907844302155691112131290245960607412375928531303362888102386060365967726846941260052499164956904884819401511670796761602143279328411384978296052645888 rfl
  have hInt13 : (65277657293981627183852730994884281380926220057895130058445564986622107657083618795682398951392217856357387343031857962987927571899779611151855904442769089172735571063 : Int) * 1099511627776 < ((1633314640043 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29597754604766305486713212599319255444474005081999970589837320336113633764844046621007019531963426147780336328208790595700192724351219901488545977188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P02AtanPositive.lo) = N3.frac (1633314640043) 1099511627776 := root129_rdn_cert (1633314640043 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633314640045 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14442916789141924124841823206445885509040833491969201468861738726350348622343891748110114533294737697129666616353184247794251492668762450162498628906226466087675887615 rfl
  have hInt17 : (65277657294021681941148013091933370729479031502131483875417578334952453872474859328006106052386721867812941556061930753326165158850756052934460413024605073656226728841 : Int) * 1099511627776 ≤ (1633314640045 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29500571788665535269715691548564482066723417550638181496904112913126173244886215238864631845609948503149834668760491167307452902479219053469326676693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G012082P02AtanPositive.hi) = N3.frac (1633314640045) 1099511627776 := root129_rup_cert (1633314640045 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P02AtanValue.lo = N3.frac (1633314640043) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P02AtanValue.hi = N3.frac (1633314640045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633314640043 : Int) * 1099511627776 = (1633314640043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P02AtanPositive.lo) = q11EdgeS002G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633314640045 : Int) * 1099511627776 = (1633314640045 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P02AtanPositive.hi) = q11EdgeS002G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P02 : EV := ⟨⟨((-480674850149 : Rat) / 1099511627776), ((-240337425073 : Rat) / 549755813888)⟩, ⟨((1411988318437 : Rat) / 2199023255552), ((1411988318439 : Rat) / 2199023255552)⟩, ⟨((1633314640043 : Rat) / 1099511627776), ((1633314640045 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P02AtU_exact : edge q11EdgeS002G012082P02U q11EdgeS002G012082Y = q11EdgeS002G012082P02 := by
  refine q11Edge082_exact q11EdgeS002G012082P02U q11EdgeS002G012082Y q11EdgeS002G012082P02LogArgument q11EdgeS002G012082P02AtanArgument q11EdgeS002G012082P02LogValue q11EdgeS002G012082P02AtanValue q11EdgeS002G012082P02
    q11EdgeS002G012082P02LogArgument_exact q11EdgeS002G012082P02AtanArgument_exact q11EdgeS002G012082P02LogValue_exact q11EdgeS002G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P02U = N3.frac (2378895319785677699501) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (2378895319785677699501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378895319785677699501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P02LogValue.lo = N3.frac (1411988318437) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082P02LogValue.hi = N3.frac (1411988318439) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1411988318437 : Int) * (2199023255552 : Int) = (1411988318437 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) = N3.frac (1411988318437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1411988318439 : Int) * (2199023255552 : Int) = (1411988318439 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) = N3.frac (1411988318439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P02AtanValue.lo = N3.frac (1633314640043) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P02AtanValue.hi = N3.frac (1633314640045) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1411988318437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787034937115 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-787034937115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2378895319785677699501 : Int) * (-787034937115 : Int) * (552532278744320795552354664448000 : Int) = (-374454745682137732700885480375923 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-374454745682137732700885480375923) (552532278744320795552354664448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1633314640043 : Int) * (4316658427690006215252770816 : Int) = (1038308828539716950759453125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.lo) = N3.frac (1038308828539716950759453125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-374454745682137732700885480375923 : Int) * 4316658427690006215252770816 + (1038308828539716950759453125 : Int) * 552532278744320795552354664448000) * (552532278744320795552354664448000 : Int) = (-241551215629053963003675480375923 : Int) * 552532278744320795552354664448000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.lo)) = N3.frac (-241551215629053963003675480375923) (552532278744320795552354664448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1411988318439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787034937113 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-787034937113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2378895319785677699501 : Int) * (-787034937113 : Int) * (2762661393721603977761773322240000 : Int) = (-1872273728405930872864856046480613 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1872273728405930872864856046480613) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1633314640045 : Int) * (4316658427690006215252770816 : Int) = (1038308828540988363876171875 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.hi) = N3.frac (1038308828540988363876171875) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1872273728405930872864856046480613 : Int) * 4316658427690006215252770816 + (1038308828540988363876171875 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-1207756078139698319984106046480613 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.hi)) = N3.frac (-1207756078139698319984106046480613) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552532278744320795552354664448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-480674850149 : Int) * 552532278744320795552354664448000 ≤ (-241551215629053963003675480375923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339201625797634318653735674314752 rfl
  have hInt80 : (-241551215629053963003675480375923 : Int) * 1099511627776 < ((-480674850149 : Int)+1) * 552532278744320795552354664448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213330652946686476898618990133247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.lo))) = N3.frac (-480674850149) 1099511627776 := root129_rdn_cert (-480674850149 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-480674850146 : Int)-1) * 2762661393721603977761773322240000 < (-1207756078139698319984106046480613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296608915822562518591626712973311 rfl
  have hInt84 : (-1207756078139698319984106046480613 : Int) * 1099511627776 ≤ (-480674850146 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466052477899041459170146609266688 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.hi))) = N3.frac (-480674850146) 1099511627776 := root129_rup_cert (-480674850146 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P02.g.lo = N3.frac (-480674850149) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-480674850149 : Int) * 1099511627776 = (-480674850149 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.lo))) = q11EdgeS002G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P02.g.hi = N3.frac (-240337425073) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-480674850146 : Int) * 549755813888 = (-240337425073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P02AtanValue.hi))) = q11EdgeS002G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P02.l.lo = N3.frac (1411988318437) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1411988318437 : Int) * 2199023255552 = (1411988318437 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.lo) = q11EdgeS002G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P02.l.hi = N3.frac (1411988318439) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1411988318439 : Int) * 2199023255552 = (1411988318439 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P02LogValue.hi) = q11EdgeS002G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P02.a.lo = N3.frac (1633314640043) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633314640043 : Int) * 1099511627776 = (1633314640043 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P02AtanValue.lo = q11EdgeS002G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P02.a.hi = N3.frac (1633314640045) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633314640045 : Int) * 1099511627776 = (1633314640045 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P02AtanValue.hi = q11EdgeS002G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P02_exact : edge (q11EdgeS002G012082X - pinnedEdge 2) q11EdgeS002G012082Y = q11EdgeS002G012082P02 := by
  rw [q11EdgeS002G012082P02U_exact]
  exact q11EdgeS002G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
