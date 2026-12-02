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
def q11EdgeS002G012082E0U : Rat := ((3007051794881280822001 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082E0LogArgument : Rat := ((9083742674720863427164084326814758245644001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082E0AtanArgument : Rat := ((3007051794881280822001 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082E0U_exact : q11EdgeS002G012082X = q11EdgeS002G012082E0U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082E0U = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007051794881280822001 : Int) * 1256312950191206245000 = (3007051794881280822001 : Int) * 1256312950191206245000 := rfl
  have hBridge6 : q11EdgeS002G012082X = q11EdgeS002G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G012082E0LogArgument_exact : q11EdgeS002G012082E0U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082E0LogArgument := by
  have hBridge1 : q11EdgeS002G012082E0U = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007051794881280822001 : Int) * (3007051794881280822001 : Int) * (1578322228818132263465305328127000025000000 : Int) = (9042360497098732590408459326814758245644001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082E0U * q11EdgeS002G012082E0U) = N3.frac (9042360497098732590408459326814758245644001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0U ^ 2) = (q11EdgeS002G012082E0U * q11EdgeS002G012082E0U) := pow_two q11EdgeS002G012082E0U
  have hBridge8 : (q11EdgeS002G012082E0U ^ 2) = N3.frac (9042360497098732590408459326814758245644001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9042360497098732590408459326814758245644001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082E0U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082E0LogArgument = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 = (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082E0U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082E0AtanArgument_exact : q11EdgeS002G012082E0U / q11EdgeS002G012082Y = q11EdgeS002G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G012082E0U = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007051794881280822001 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (3007051794881280822001 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082E0U / q11EdgeS002G012082Y) = N3.frac (3007051794881280822001) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082E0AtanArgument = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007051794881280822001 : Int) * 203426098675000000000 = (3007051794881280822001 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082E0U / q11EdgeS002G012082Y) = q11EdgeS002G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082E0LogK : Int := 3
def q11EdgeS002G012082E0LogDown : Rat := ((791004564231 : Rat) / 1099511627776)
def q11EdgeS002G012082E0LogUp : Rat := ((98875570529 : Rat) / 137438953472)
def q11EdgeS002G012082E0LogY : Rat := ((-308507063545 : Rat) / 1890516192007)
theorem q11EdgeS002G012082E0LogK_exact : logRed q11EdgeS002G012082E0LogArgument = q11EdgeS002G012082E0LogK := by
  have hBridge1 : q11EdgeS002G012082E0LogArgument = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-716671706858795004524170776115761434643999 : Int) * 9083742674720863427164084326814758245644001 + (4124671913309548808485947082442688246627757 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082E0LogArgument.num = (9083742674720863427164084326814758245644001 : Int) ∧ q11EdgeS002G012082E0LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-716671706858795004524170776115761434643999) (4124671913309548808485947082442688246627757) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9083742674720863427164084326814758245644001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9083742674720863427164084326814758245644001 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9083742674720863427164084326814758245644001 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9083742674720863427164084326814758245644001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082E0LogArgument / pow2z (2 : Int)) = N3.frac (9083742674720863427164084326814758245644001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6313288915272529053861221312508000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313288915272529053861221312508000099999999 rfl
  have hInt41 : (4 : Int) * 6313288915272529053861221312508000100000000 < (9083742674720863427164084326814758245644001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998072363072474066047367730412274336932002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9083742674720863427164084326814758245644001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G012082E0LogDown_exact : rdn (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK) = q11EdgeS002G012082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogArgument = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12626577830545058107722442625016000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9083742674720863427164084326814758245644001 : Int) * 1 * (12626577830545058107722442625016000200000000 : Int) = (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK) = N3.frac (9083742674720863427164084326814758245644001) (12626577830545058107722442625016000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12626577830545058107722442625016000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791004564231 : Int) * 12626577830545058107722442625016000200000000 ≤ (9083742674720863427164084326814758245644001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553583519804189120943026284344754719371776 rfl
  have hInt18 : (9083742674720863427164084326814758245644001 : Int) * 1099511627776 < ((791004564231 : Int)+1) * 12626577830545058107722442625016000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11072994310740868986779416340671245480628223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK)) = N3.frac (791004564231) 1099511627776 := root129_rdn_cert (791004564231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082E0LogDown = N3.frac (791004564231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791004564231 : Int) * 1099511627776 = (791004564231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK)) = q11EdgeS002G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082E0LogUp_exact : rup (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK) = q11EdgeS002G012082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogArgument = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12626577830545058107722442625016000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9083742674720863427164084326814758245644001 : Int) * 1 * (12626577830545058107722442625016000200000000 : Int) = (9083742674720863427164084326814758245644001 : Int) * 1578322228818132263465305328127000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK) = N3.frac (9083742674720863427164084326814758245644001) (12626577830545058107722442625016000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12626577830545058107722442625016000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791004564232 : Int)-1) * 12626577830545058107722442625016000200000000 < (9083742674720863427164084326814758245644001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553583519804189120943026284344754719371775 rfl
  have hInt18 : (9083742674720863427164084326814758245644001 : Int) * 1099511627776 ≤ (791004564232 : Int) * 12626577830545058107722442625016000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11072994310740868986779416340671245480628224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK)) = N3.frac (791004564232) 1099511627776 := root129_rup_cert (791004564232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082E0LogUp = N3.frac (98875570529) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791004564232 : Int) * 137438953472 = (98875570529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082E0LogArgument / pow2z q11EdgeS002G012082E0LogK)) = q11EdgeS002G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082E0LogY_exact : logCoordinate q11EdgeS002G012082E0LogDown = q11EdgeS002G012082E0LogY := by
  have hBridge1 : q11EdgeS002G012082E0LogDown = N3.frac (791004564231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791004564231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308507063545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082E0LogDown - (1 : Rat)) = N3.frac (-308507063545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791004564231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890516192007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082E0LogDown + (1 : Rat)) = N3.frac (1890516192007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308507063545 : Int) * 1099511627776 * (1890516192007 : Int) = (-308507063545 : Int) * 1099511627776 * (1890516192007 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082E0LogDown - (1 : Rat)) / (q11EdgeS002G012082E0LogDown + (1 : Rat))) = N3.frac (-308507063545) (1890516192007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082E0LogDown = ((q11EdgeS002G012082E0LogDown - (1 : Rat)) / (q11EdgeS002G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082E0LogDown = N3.frac (-308507063545) (1890516192007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt23 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308507063545 : Int) * 1890516192007 = (-308507063545 : Int) * 1890516192007 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082E0LogDown = q11EdgeS002G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082E0LogH0 : Rat := ((407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332 : Rat) / 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557)
def q11EdgeS002G012082E0LogH1 : Rat := ((38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991 : Rat) / 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093)
def q11EdgeS002G012082E0LogH2 : Rat := ((32253025354069634430683394142006623817274141436295344995321152041682700897632 : Rat) / 158192411768270879354634842226806416009323421288561576183982125695200453413785)
def q11EdgeS002G012082E0LogH3 : Rat := ((1291374029120723516175211111993298152091884220288399 : Rat) / 8852273840874302067934181547425165202887578378495893)
def q11EdgeS002G012082E0LogH4 : Rat := ((40171155668961557009271764 : Rat) / 353831095751824160978116851)
def q11EdgeS002G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082E0LogP1 : Rat := ((95176608257158667967025 : Rat) / 3574051472240648090688049)
def q11EdgeS002G012082E0LogP2 : Rat := ((9058586759336643535929971212974609846487350625 : Rat) / 12773843926225544109573133546068059455826231426401)
def q11EdgeS002G012082E0LogP3 : Rat := ((862165563356868166549681702490004673121670932588713805886047113140625 : Rat) / 45654375690698666480414095880752212412503151887030757917455158930793781649)
def q11EdgeS002G012082E0LogP4 : Rat := ((82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625 : Rat) / 163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801)
def q11EdgeS002G012082E0LogP5 : Rat := ((7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625 : Rat) / 583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249)
def q11EdgeS002G012082E0LogP6 : Rat := ((743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625 : Rat) / 2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201)
theorem q11EdgeS002G012082E0LogH6_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 6 0 = q11EdgeS002G012082E0LogH6 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082E0LogH5_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 5 1 = q11EdgeS002G012082E0LogH5 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3574051472240648090688049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH6)) = q11EdgeS002G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 5 0 q11EdgeS002G012082E0LogH6 q11EdgeS002G012082E0LogH5 q11EdgeS002G012082E0LogH6_exact hBridge32
theorem q11EdgeS002G012082E0LogH4_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 4 2 = q11EdgeS002G012082E0LogH4 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH4 = N3.frac (40171155668961557009271764) (353831095751824160978116851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39314566194647128997568539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (1 : Int) * (39314566194647128997568539 : Int) = (95176608257158667967025 : Int) * 3574051472240648090688049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH5) = N3.frac (95176608257158667967025) (39314566194647128997568539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39314566194647128997568539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353831095751824160978116851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39314566194647128997568539 + (95176608257158667967025 : Int) * 9) * (353831095751824160978116851 : Int) = (40171155668961557009271764 : Int) * 9 * 39314566194647128997568539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH5)) = N3.frac (40171155668961557009271764) (353831095751824160978116851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353831095751824160978116851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353831095751824160978116851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40171155668961557009271764 : Int) * 353831095751824160978116851 = (40171155668961557009271764 : Int) * 353831095751824160978116851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH5)) = q11EdgeS002G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 4 1 q11EdgeS002G012082E0LogH5 q11EdgeS002G012082E0LogH4 q11EdgeS002G012082E0LogH5_exact hBridge32
theorem q11EdgeS002G012082E0LogH3_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 3 3 = q11EdgeS002G012082E0LogH3 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH3 = N3.frac (1291374029120723516175211111993298152091884220288399) (8852273840874302067934181547425165202887578378495893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH4 = N3.frac (40171155668961557009271764) (353831095751824160978116851) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353831095751824160978116851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1264610548696328866847740221060737886126796911213699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (40171155668961557009271764 : Int) * (1264610548696328866847740221060737886126796911213699 : Int) = (3823354346342092761067270133222895137869615582100 : Int) * 3574051472240648090688049 * 353831095751824160978116851 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH4) = N3.frac (3823354346342092761067270133222895137869615582100) (1264610548696328866847740221060737886126796911213699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1264610548696328866847740221060737886126796911213699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8852273840874302067934181547425165202887578378495893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1264610548696328866847740221060737886126796911213699 + (3823354346342092761067270133222895137869615582100 : Int) * 7) * (8852273840874302067934181547425165202887578378495893 : Int) = (1291374029120723516175211111993298152091884220288399 : Int) * 7 * 1264610548696328866847740221060737886126796911213699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH4)) = N3.frac (1291374029120723516175211111993298152091884220288399) (8852273840874302067934181547425165202887578378495893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8852273840874302067934181547425165202887578378495893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8852273840874302067934181547425165202887578378495893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1291374029120723516175211111993298152091884220288399 : Int) * 8852273840874302067934181547425165202887578378495893 = (1291374029120723516175211111993298152091884220288399 : Int) * 8852273840874302067934181547425165202887578378495893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH4)) = q11EdgeS002G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 3 2 q11EdgeS002G012082E0LogH4 q11EdgeS002G012082E0LogH3 q11EdgeS002G012082E0LogH4_exact hBridge32
theorem q11EdgeS002G012082E0LogH2_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 2 4 = q11EdgeS002G012082E0LogH2 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH2 = N3.frac (32253025354069634430683394142006623817274141436295344995321152041682700897632) (158192411768270879354634842226806416009323421288561576183982125695200453413785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH3 = N3.frac (1291374029120723516175211111993298152091884220288399) (8852273840874302067934181547425165202887578378495893) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8852273840874302067934181547425165202887578378495893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31638482353654175870926968445361283201864684257712315236796425139040090682757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (1291374029120723516175211111993298152091884220288399 : Int) * (31638482353654175870926968445361283201864684257712315236796425139040090682757 : Int) = (122908600083091711951285139329068123081891435716605951704945380528522042975 : Int) * 3574051472240648090688049 * 8852273840874302067934181547425165202887578378495893 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH3) = N3.frac (122908600083091711951285139329068123081891435716605951704945380528522042975) (31638482353654175870926968445361283201864684257712315236796425139040090682757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31638482353654175870926968445361283201864684257712315236796425139040090682757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158192411768270879354634842226806416009323421288561576183982125695200453413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31638482353654175870926968445361283201864684257712315236796425139040090682757 + (122908600083091711951285139329068123081891435716605951704945380528522042975 : Int) * 5) * (158192411768270879354634842226806416009323421288561576183982125695200453413785 : Int) = (32253025354069634430683394142006623817274141436295344995321152041682700897632 : Int) * 5 * 31638482353654175870926968445361283201864684257712315236796425139040090682757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH3)) = N3.frac (32253025354069634430683394142006623817274141436295344995321152041682700897632) (158192411768270879354634842226806416009323421288561576183982125695200453413785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158192411768270879354634842226806416009323421288561576183982125695200453413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158192411768270879354634842226806416009323421288561576183982125695200453413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32253025354069634430683394142006623817274141436295344995321152041682700897632 : Int) * 158192411768270879354634842226806416009323421288561576183982125695200453413785 = (32253025354069634430683394142006623817274141436295344995321152041682700897632 : Int) * 158192411768270879354634842226806416009323421288561576183982125695200453413785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH3)) = q11EdgeS002G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 2 3 q11EdgeS002G012082E0LogH3 q11EdgeS002G012082E0LogH2 q11EdgeS002G012082E0LogH3_exact hBridge32
theorem q11EdgeS002G012082E0LogH1_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 1 5 = q11EdgeS002G012082E0LogH1 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH1 = N3.frac (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991) (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH2 = N3.frac (32253025354069634430683394142006623817274141436295344995321152041682700897632) (158192411768270879354634842226806416009323421288561576183982125695200453413785) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158192411768270879354634842226806416009323421288561576183982125695200453413785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (32253025354069634430683394142006623817274141436295344995321152041682700897632 : Int) * (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) = (613946711846498367774337726950858908077161178842692841014229216343009754751811569031792482415316960 : Int) * 3574051472240648090688049 * 158192411768270879354634842226806416009323421288561576183982125695200453413785 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH2) = N3.frac (613946711846498367774337726950858908077161178842692841014229216343009754751811569031792482415316960) (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 + (613946711846498367774337726950858908077161178842692841014229216343009754751811569031792482415316960 : Int) * 3) * (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) = (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991 : Int) * 3 * 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH2)) = N3.frac (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991) (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991 : Int) * 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 = (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991 : Int) * 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH2)) = q11EdgeS002G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 1 4 q11EdgeS002G012082E0LogH2 q11EdgeS002G012082E0LogH1 q11EdgeS002G012082E0LogH2_exact hBridge32
theorem q11EdgeS002G012082E0LogH0_exact : hsum (q11EdgeS002G012082E0LogY ^ 2) 0 6 = q11EdgeS002G012082E0LogH0 := by
  have hBridge1 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt2 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge6 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge8 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E0LogH0 = N3.frac (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332) (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E0LogH1 = N3.frac (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991) (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093) := rfl
  have hInt19 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95176608257158667967025 : Int) * (38306468190358989108143611615435228687782241108986737466158103350533576083625700450707680261852073991 : Int) * (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) = (3645879716669107219975986422726156960101020807998008320677695904511296028832406567480425273985061441374087331928431848146775 : Int) * 3574051472240648090688049 * 113077564435537472221107821665453109339115239790432133875431622402571698986621666645027663338310271093 := rfl
  have hBridge23 : ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH1) = N3.frac (3645879716669107219975986422726156960101020807998008320677695904511296028832406567480425273985061441374087331928431848146775) (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 + (3645879716669107219975986422726156960101020807998008320677695904511296028832406567480425273985061441374087331928431848146775 : Int) * 1) * (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) = (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332 : Int) * 1 * 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH1)) = N3.frac (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332) (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332 : Int) * 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 = (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332 : Int) * 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082E0LogY ^ 2) * q11EdgeS002G012082E0LogH1)) = q11EdgeS002G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 0 5 q11EdgeS002G012082E0LogH1 q11EdgeS002G012082E0LogH0 q11EdgeS002G012082E0LogH1_exact hBridge32
theorem q11EdgeS002G012082E0LogP0_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082E0LogP0 := by
  have hBridge1 : q11EdgeS002G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082E0LogP1_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082E0LogP1 := by
  have hBridge1 : q11EdgeS002G012082E0LogP1 = N3.frac (95176608257158667967025) (3574051472240648090688049) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95176608257158667967025 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP0 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95176608257158667967025 : Int) * 3574051472240648090688049 = (95176608257158667967025 : Int) * 3574051472240648090688049 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP0 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 0 q11EdgeS002G012082E0LogP0 q11EdgeS002G012082E0LogP1 q11EdgeS002G012082E0LogP0_exact hBridge19
theorem q11EdgeS002G012082E0LogP2_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082E0LogP2 := by
  have hBridge1 : q11EdgeS002G012082E0LogP2 = N3.frac (9058586759336643535929971212974609846487350625) (12773843926225544109573133546068059455826231426401) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP1 = N3.frac (95176608257158667967025) (3574051472240648090688049) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12773843926225544109573133546068059455826231426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95176608257158667967025 : Int) * (95176608257158667967025 : Int) * (12773843926225544109573133546068059455826231426401 : Int) = (9058586759336643535929971212974609846487350625 : Int) * 3574051472240648090688049 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP1 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (9058586759336643535929971212974609846487350625) (12773843926225544109573133546068059455826231426401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12773843926225544109573133546068059455826231426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12773843926225544109573133546068059455826231426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9058586759336643535929971212974609846487350625 : Int) * 12773843926225544109573133546068059455826231426401 = (9058586759336643535929971212974609846487350625 : Int) * 12773843926225544109573133546068059455826231426401 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP1 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 1 q11EdgeS002G012082E0LogP1 q11EdgeS002G012082E0LogP2 q11EdgeS002G012082E0LogP1_exact hBridge19
theorem q11EdgeS002G012082E0LogP3_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082E0LogP3 := by
  have hBridge1 : q11EdgeS002G012082E0LogP3 = N3.frac (862165563356868166549681702490004673121670932588713805886047113140625) (45654375690698666480414095880752212412503151887030757917455158930793781649) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP2 = N3.frac (9058586759336643535929971212974609846487350625) (12773843926225544109573133546068059455826231426401) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (12773843926225544109573133546068059455826231426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45654375690698666480414095880752212412503151887030757917455158930793781649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9058586759336643535929971212974609846487350625 : Int) * (95176608257158667967025 : Int) * (45654375690698666480414095880752212412503151887030757917455158930793781649 : Int) = (862165563356868166549681702490004673121670932588713805886047113140625 : Int) * 12773843926225544109573133546068059455826231426401 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP2 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (862165563356868166549681702490004673121670932588713805886047113140625) (45654375690698666480414095880752212412503151887030757917455158930793781649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45654375690698666480414095880752212412503151887030757917455158930793781649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45654375690698666480414095880752212412503151887030757917455158930793781649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (862165563356868166549681702490004673121670932588713805886047113140625 : Int) * 45654375690698666480414095880752212412503151887030757917455158930793781649 = (862165563356868166549681702490004673121670932588713805886047113140625 : Int) * 45654375690698666480414095880752212412503151887030757917455158930793781649 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP2 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 2 q11EdgeS002G012082E0LogP2 q11EdgeS002G012082E0LogP3 q11EdgeS002G012082E0LogP2_exact hBridge19
theorem q11EdgeS002G012082E0LogP4_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082E0LogP4 := by
  have hBridge1 : q11EdgeS002G012082E0LogP4 = N3.frac (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625) (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP3 = N3.frac (862165563356868166549681702490004673121670932588713805886047113140625) (45654375690698666480414095880752212412503151887030757917455158930793781649) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (45654375690698666480414095880752212412503151887030757917455158930793781649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (862165563356868166549681702490004673121670932588713805886047113140625 : Int) * (95176608257158667967025 : Int) * (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 : Int) = (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625 : Int) * 45654375690698666480414095880752212412503151887030757917455158930793781649 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP3 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625) (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625 : Int) * 163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 = (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625 : Int) * 163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP3 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 3 q11EdgeS002G012082E0LogP3 q11EdgeS002G012082E0LogP4 q11EdgeS002G012082E0LogP3_exact hBridge19
theorem q11EdgeS002G012082E0LogP5_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082E0LogP5 := by
  have hBridge1 : q11EdgeS002G012082E0LogP5 = N3.frac (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625) (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP4 = N3.frac (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625) (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82057994076429153435269684832489373336195541570126833989648733909670512151396018131687890625 : Int) * (95176608257158667967025 : Int) * (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 : Int) = (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625 : Int) * 163171088651569223984282570945819782596125887143480712662960494087405049042744107712882631079812801 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP4 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625) (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625 : Int) * 583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 = (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625 : Int) * 583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP4 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 4 q11EdgeS002G012082E0LogP4 q11EdgeS002G012082E0LogP5 q11EdgeS002G012082E0LogP4_exact hBridge19
theorem q11EdgeS002G012082E0LogP6_exact : (q11EdgeS002G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082E0LogP6 := by
  have hBridge1 : q11EdgeS002G012082E0LogP6 = N3.frac (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625) (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201) := rfl
  have hBridge2 : q11EdgeS002G012082E0LogP5 = N3.frac (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625) (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249) := rfl
  have hBridge3 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hInt4 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge8 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge10 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge9.trans hBridge8
  have hInt11 : (583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7810001556580544029021065106696711787959487785307090760865270841577279593481289693539979969418922846962279306640625 : Int) * (95176608257158667967025 : Int) * (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 : Int) = (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625 : Int) * 583181869622250291030413341183074969945966371265136408032779003748302329706079392195392375442708405029765841550034207915249 * 3574051472240648090688049 := rfl
  have hBridge15 : (q11EdgeS002G012082E0LogP5 * (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625) (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625 : Int) * 2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 = (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625 : Int) * 2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 := rfl
  have hBridge19 : (q11EdgeS002G012082E0LogP5 * (q11EdgeS002G012082E0LogY ^ 2)) = q11EdgeS002G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0LogY ^ 2) 5 q11EdgeS002G012082E0LogP5 q11EdgeS002G012082E0LogP6 q11EdgeS002G012082E0LogP5_exact hBridge19
def q11EdgeS002G012082E0LogPositive : QI := ⟨((1924281571581 : Rat) / 1099511627776), ((962140785923 : Rat) / 549755813888)⟩
theorem q11EdgeS002G012082E0LogPositive_exact : logPos q11EdgeS002G012082E0LogArgument q11EdgeS002G012082E0LogK = q11EdgeS002G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082E0LogArgument q11EdgeS002G012082E0LogK q11EdgeS002G012082E0LogDown q11EdgeS002G012082E0LogUp q11EdgeS002G012082E0LogY q11EdgeS002G012082E0LogH0 q11EdgeS002G012082E0LogP6 q11EdgeS002G012082E0LogPositive
    q11EdgeS002G012082E0LogDown_exact q11EdgeS002G012082E0LogUp_exact q11EdgeS002G012082E0LogY_exact q11EdgeS002G012082E0LogH0_exact q11EdgeS002G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0LogDown = N3.frac (791004564231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082E0LogUp = N3.frac (98875570529) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G012082E0LogY = N3.frac (-308507063545) (1890516192007) := rfl
  have hBridge7 : q11EdgeS002G012082E0LogH0 = N3.frac (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332) (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557) := rfl
  have hBridge8 : q11EdgeS002G012082E0LogP6 = N3.frac (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625) (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791004564231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791004564230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890516192007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890516192006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308507063545 : Int) * 1 < (0 : Int) * 1890516192007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308507063544 rfl
  have hBridge16 : q11EdgeS002G012082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082E0LogY) = N3.frac (308507063545) (1890516192007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308507063545) (1890516192007))
  have hInt18 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308507063545 : Int) * (407790915364888558904052431862597111132655716094737539087393545502084810515145425358887341455781986127001815526102137933414332 : Int) * (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) = (-125806377839549391503655979154646029672935643929846673211331441850634527567575253926110311480995046001749257542841559873584210301137726940 : Int) * 1890516192007 * 404145035648219451684076445439870954172554695286739530766715849597573514486313018791406916181796924685627728194173706085267557 := rfl
  have hBridge22 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0) = N3.frac (-125806377839549391503655979154646029672935643929846673211331441850634527567575253926110311480995046001749257542841559873584210301137726940) (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-125806377839549391503655979154646029672935643929846673211331441850634527567575253926110311480995046001749257542841559873584210301137726940 : Int) * (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) = (-251612755679098783007311958309292059345871287859693346422662883701269055135150507852220622961990092003498515085683119747168420602275453880 : Int) * 1 * 764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) = N3.frac (-251612755679098783007311958309292059345871287859693346422662883701269055135150507852220622961990092003498515085683119747168420602275453880) (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3940444527613681458667150982399395445855549885916755130125134023358757293226292122306897715257016295350990502413857892766472216425942852227575147066680306706407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308507063545 : Int) * (743329458638465856587523073292718120154033950301197382591172945001349100814887997818713951795060733625542942182645174361085519551025390625 : Int) * (3940444527613681458667150982399395445855549885916755130125134023358757293226292122306897715257016295350990502413857892766472216425942852227575147066680306706407 : Int) = (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 1890516192007 * 2084322019707457340058158455073940110781147070514637041855884598562468224041719736161141367840708928334905020435558140738433468778655040446289159201 := rfl
  have hBridge32 : ((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) = N3.frac (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625) (3940444527613681458667150982399395445855549885916755130125134023358757293226292122306897715257016295350990502413857892766472216425942852227575147066680306706407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890516192007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308507063545 : Int) * (-308507063545 : Int) * (3574051472240648090688049 : Int) = (95176608257158667967025 : Int) * 1890516192007 * 1890516192007 := rfl
  have hBridge37 : (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) = N3.frac (95176608257158667967025) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082E0LogY ^ 2) = (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogY) := pow_two q11EdgeS002G012082E0LogY
  have hBridge39 : (q11EdgeS002G012082E0LogY ^ 2) = N3.frac (95176608257158667967025) (3574051472240648090688049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3574051472240648090688049 - (95176608257158667967025 : Int) * 1) * (3574051472240648090688049 : Int) = (3478874863983489422721024 : Int) * 1 * 3574051472240648090688049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2)) = N3.frac (3478874863983489422721024) (3574051472240648090688049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3940444527613681458667150982399395445855549885916755130125134023358757293226292122306897715257016295350990502413857892766472216425942852227575147066680306706407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3574051472240648090688049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3835510911498569189466897965348070501228326593003261559816035883946813505141015264171861825077585053485871138899866087227072642527323712507782179653914388856832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3478874863983489422721024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 3574051472240648090688049 * (3835510911498569189466897965348070501228326593003261559816035883946813505141015264171861825077585053485871138899866087227072642527323712507782179653914388856832 : Int) = (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 3940444527613681458667150982399395445855549885916755130125134023358757293226292122306897715257016295350990502413857892766472216425942852227575147066680306706407 * (3478874863983489422721024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))) = N3.frac (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625) (3835510911498569189466897965348070501228326593003261559816035883946813505141015264171861825077585053485871138899866087227072642527323712507782179653914388856832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3835510911498569189466897965348070501228326593003261559816035883946813505141015264171861825077585053485871138899866087227072642527323712507782179653914388856832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * (1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 : Int) = (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 1 * 3835510911498569189466897965348070501228326593003261559816035883946813505141015264171861825077585053485871138899866087227072642527323712507782179653914388856832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2)))) = N3.frac (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625) (1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G012082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G012082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((98875570529 : Int) * 1099511627776 - (791004564231 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791004564231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791004564231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791004564231 : Int) = (1 : Int) * 1099511627776 * (791004564231 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) / q11EdgeS002G012082E0LogDown) = N3.frac (1) (791004564231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-251612755679098783007311958309292059345871287859693346422662883701269055135150507852220622961990092003498515085683119747168420602275453880 : Int) * 1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 - (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899) * (9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104 : Int) = (-2977310515331552942293006988025922585389460878922615406500976201229068293378137239135816851321877976275735911654190115649517276121739516862827198688520377137855 : Int) * 764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 * 1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) = N3.frac (-2977310515331552942293006988025922585389460878922615406500976201229068293378137239135816851321877976275735911654190115649517276121739516862827198688520377137855) (9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2977310515331552942293006988025922585389460878922615406500976201229068293378137239135816851321877976275735911654190115649517276121739516862827198688520377137855 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104) * (4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000 : Int) = (7544804867412704564455369394486880044428054707304217119987890965034160012719804124443858694397338673093990668295973924080784501784172624192552112145008269728741427788233684277 : Int) * 9040847148532341660886259489749023324323912683507687962423513155017488976403821694119388587682879054645267684549684348463814085957263036625486566327083916591104 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogK : Rat) * L2.lo)) = N3.frac (7544804867412704564455369394486880044428054707304217119987890965034160012719804124443858694397338673093990668295973924080784501784172624192552112145008269728741427788233684277) (4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-251612755679098783007311958309292059345871287859693346422662883701269055135150507852220622961990092003498515085683119747168420602275453880 : Int) * 1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 + (229322388531047635199559837626470281480133497093658872800642668499615997155827262825115806516616868565749694699067575802803015155307530055455322265625 : Int) * 764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899) * (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) = (-20841173592185592953001904993010508814379187574769497037325347803761061932672304861666118612795502603833438056239850959408160929867177617789493407159591370433735 : Int) * 764042733812205104627645724831669136371783710124415048667965665042616423993904339006959236634013750187256308308059705512206465103379816899 * 1917755455749284594733448982674035250614163296501630779908017941973406752570507632085930912538792526742935569449933043613536321263661856253891089826957194428416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) = N3.frac (-20841173592185592953001904993010508814379187574769497037325347803761061932672304861666118612795502603833438056239850959408160929867177617789493407159591370433735) (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791004564231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20841173592185592953001904993010508814379187574769497037325347803761061932672304861666118612795502603833438056239850959408160929867177617789493407159591370433735 : Int) * 791004564231 + (1 : Int) * 63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728) * (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) = (-20841173592105585917769116163630973658066776535176430367436252935033371914680163379308449094425676786532148262941112253850149573746423205381568827864562387330247 : Int) * 63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 * 791004564231 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) / q11EdgeS002G012082E0LogDown)) = N3.frac (-20841173592105585917769116163630973658066776535176430367436252935033371914680163379308449094425676786532148262941112253850149573746423205381568827864562387330247) (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20841173592105585917769116163630973658066776535176430367436252935033371914680163379308449094425676786532148262941112253850149573746423205381568827864562387330247 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728) * (30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000 : Int) = (52813634079144145058521622847260622895748494894644633178329134574721812610218634455298159682293568827471433308108914930191554850044758364758765691940346458697824486387022826381 : Int) * 63285930039726391626203816428243163270267388784553815736964592085122422834826751858835720113780153382516873791847790439246698601700841256378405964289587416137728 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) / q11EdgeS002G012082E0LogDown)) + ((q11EdgeS002G012082E0LogK : Rat) * L2.hi)) = N3.frac (52813634079144145058521622847260622895748494894644633178329134574721812610218634455298159682293568827471433308108914930191554850044758364758765691940346458697824486387022826381) (30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924281571581 : Int) * 4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000 ≤ (7544804867412704564455369394486880044428054707304217119987890965034160012719804124443858694397338673093990668295973924080784501784172624192552112145008269728741427788233684277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1725653696922824837787792398426054111263284869270516190657883131916927844116143288150924479913264869547271112363460428765364108610059738628458456335275927247177619277927677952 rfl
  have hInt115 : (7544804867412704564455369394486880044428054707304217119987890965034160012719804124443858694397338673093990668295973924080784501784172624192552112145008269728741427788233684277 : Int) * 1099511627776 < ((1924281571581 : Int)+1) * 4311011862054987745707635636209975874101597158197254162990337922581428993417654845294660848466338660547860948824731992942721407869941252053015978969137152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2585358165132162907919843237783921762838312288926737972332454790664501149301511557143736368553073791000589836461271564177357299259881513424557522633861224752822380722072322047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogK : Rat) * L2.lo))) = N3.frac (1924281571581) 1099511627776 := root129_rdn_cert (1924281571581 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924281571846 : Int)-1) * 30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000 < (52813634079144145058521622847260622895748494894644633178329134574721812610218634455298159682293568827471433308108914930191554850044758364758765691940346458697824486387022826381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22520828307460539831996488211877923907164679712962261648812961214867011251766701984864259551499054540018901657270096145786515293807970524484387534615356257346620956641545158655 rfl
  have hInt119 : (52813634079144145058521622847260622895748494894644633178329134574721812610218634455298159682293568827471433308108914930191554850044758364758765691940346458697824486387022826381 : Int) * 1099511627776 ≤ (1924281571846 : Int) * 30177083034384914219953449453469831118711180107380779140932365458070002953923583917062625939264370623835026641773123950599049855089588764371111852783960064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7656254726924374387956961241591907211546500394418517492119404243202991702156881932198366387765316083816124984503027804812534561281618239886724318168603806653379043358454841344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) / q11EdgeS002G012082E0LogDown)) + ((q11EdgeS002G012082E0LogK : Rat) * L2.hi))) = N3.frac (1924281571846) 1099511627776 := root129_rup_cert (1924281571846 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082E0LogPositive.lo = N3.frac (1924281571581) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082E0LogPositive.hi = N3.frac (962140785923) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924281571581 : Int) * 1099511627776 = (1924281571581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogK : Rat) * L2.lo))) = q11EdgeS002G012082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924281571846 : Int) * 549755813888 = (962140785923 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082E0LogY * q11EdgeS002G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E0LogY) * q11EdgeS002G012082E0LogP6) / ((1 : Rat) - (q11EdgeS002G012082E0LogY ^ 2))))) + ((q11EdgeS002G012082E0LogUp - q11EdgeS002G012082E0LogDown) / q11EdgeS002G012082E0LogDown)) + ((q11EdgeS002G012082E0LogK : Rat) * L2.hi))) = q11EdgeS002G012082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082E0LogValue : QI := ⟨((1924281571581 : Rat) / 1099511627776), ((962140785923 : Rat) / 549755813888)⟩
theorem q11EdgeS002G012082E0LogValue_exact : logI q11EdgeS002G012082E0LogArgument = q11EdgeS002G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082E0LogArgument q11EdgeS002G012082E0LogK q11EdgeS002G012082E0LogPositive q11EdgeS002G012082E0LogValue q11EdgeS002G012082E0LogK_exact q11EdgeS002G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0LogArgument = N3.frac (9083742674720863427164084326814758245644001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (9083742674720863427164084326814758245644001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9083742674720863427164084326814758245644000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082E0LogPositive.lo = N3.frac (1924281571581) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082E0LogPositive.hi = N3.frac (962140785923) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G012082E0LogValue.lo = N3.frac (1924281571581) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082E0LogValue.hi = N3.frac (962140785923) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1924281571581 : Int) * 1099511627776 = (1924281571581 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082E0LogPositive.lo = q11EdgeS002G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (962140785923 : Int) * 549755813888 = (962140785923 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G012082E0LogPositive.hi = q11EdgeS002G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082E0AtanMagnitude : Rat := ((3007051794881280822001 : Rat) / 203426098675000000000)
def q11EdgeS002G012082E0AtanReduced : Rat := ((203426098675000000000 : Rat) / 3007051794881280822001)
def q11EdgeS002G012082E0AtanRatio : Rat := ((203426098675000000000 : Rat) / 3007051794881280822001)
def q11EdgeS002G012082E0AtanDown : Rat := ((74381612337 : Rat) / 1099511627776)
def q11EdgeS002G012082E0AtanUp : Rat := ((37190806169 : Rat) / 549755813888)
def q11EdgeS002G012082E0AtanIndex : Nat := 0
theorem q11EdgeS002G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082E0AtanArgument = q11EdgeS002G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082E0AtanArgument = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (3007051794881280822001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007051794881280822001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082E0AtanMagnitude = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007051794881280822001 : Int) * 203426098675000000000 = (3007051794881280822001 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082E0AtanArgument = q11EdgeS002G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082E0AtanMagnitude = q11EdgeS002G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G012082E0AtanMagnitude = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (3007051794881280822001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2803625696206280822000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (3007051794881280822001 : Int) = (203426098675000000000 : Int) * 1 * (3007051794881280822001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082E0AtanMagnitude) = N3.frac (203426098675000000000) (3007051794881280822001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082E0AtanReduced = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hInt14 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 3007051794881280822001 = (203426098675000000000 : Int) * 3007051794881280822001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082E0AtanMagnitude) = q11EdgeS002G012082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082E0AtanIndex_exact : atIdx q11EdgeS002G012082E0AtanReduced = q11EdgeS002G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G012082E0AtanReduced = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007051794881280822001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007051794881280822000 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 3007051794881280822001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379643005481280822000 rfl
  have hBridge13 : q11EdgeS002G012082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082E0AtanIndex]
theorem q11EdgeS002G012082E0AtanRatio_exact : (q11EdgeS002G012082E0AtanReduced - (q11EdgeS002G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082E0AtanReduced * ((q11EdgeS002G012082E0AtanIndex : Rat) / 4)) = q11EdgeS002G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G012082E0AtanReduced = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 3007051794881280822001) * (3007051794881280822001 : Int) = (203426098675000000000 : Int) * 3007051794881280822001 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082E0AtanReduced - ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (3007051794881280822001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007051794881280822001 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082E0AtanReduced * ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082E0AtanReduced * ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (3007051794881280822001 : Int) = (203426098675000000000 : Int) * 3007051794881280822001 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082E0AtanReduced - ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082E0AtanReduced * ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (3007051794881280822001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082E0AtanRatio = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hInt35 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007051794881280822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 3007051794881280822001 = (203426098675000000000 : Int) * 3007051794881280822001 := rfl
  have hBridge38 : ((q11EdgeS002G012082E0AtanReduced - ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082E0AtanReduced * ((q11EdgeS002G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082E0AtanDown_exact : rdn q11EdgeS002G012082E0AtanRatio = q11EdgeS002G012082E0AtanDown := by
  have hBridge1 : q11EdgeS002G012082E0AtanRatio = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hInt2 : 0 < (3007051794881280822001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74381612337 : Int) * 3007051794881280822001 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2130975756688917373663 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((74381612337 : Int)+1) * 3007051794881280822001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876076038192363448337 rfl
  have hBridge5 : (rdn q11EdgeS002G012082E0AtanRatio) = N3.frac (74381612337) 1099511627776 := root129_rdn_cert (74381612337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74381612337 : Int) * 1099511627776 = (74381612337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082E0AtanRatio) = q11EdgeS002G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082E0AtanUp_exact : rup q11EdgeS002G012082E0AtanRatio = q11EdgeS002G012082E0AtanUp := by
  have hBridge1 : q11EdgeS002G012082E0AtanRatio = N3.frac (203426098675000000000) (3007051794881280822001) := rfl
  have hInt2 : 0 < (3007051794881280822001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74381612338 : Int)-1) * 3007051794881280822001 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130975756688917373662 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (74381612338 : Int) * 3007051794881280822001 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 876076038192363448338 rfl
  have hBridge5 : (rup q11EdgeS002G012082E0AtanRatio) = N3.frac (74381612338) 1099511627776 := root129_rup_cert (74381612338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082E0AtanUp = N3.frac (37190806169) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74381612338 : Int) * 549755813888 = (37190806169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082E0AtanRatio) = q11EdgeS002G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082E0AtanH0 : Rat := ((992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G012082E0AtanH1 : Rat := ((820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G012082E0AtanH2 : Rat := ((135604074390744255283371386219794506503122003508336738974881651329200818557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G012082E0AtanH3 : Rat := ((16019508170388485839494866581141571793141720533831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G012082E0AtanH4 : Rat := ((13248390397476255166353815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082E0AtanP1 : Rat := ((5532624253851750601569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082E0AtanP2 : Rat := ((30609931134308640081221457593187153385261761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082E0AtanP3 : Rat := ((169353247402407809758446772868172933912638452433988912750282303009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082E0AtanP4 : Rat := ((936967884047117429218857225760856693332762689150687422967964050921617483139490488821121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082E0AtanP5 : Rat := ((5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082E0AtanP6 : Rat := ((28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082E0AtanH6_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 6 0 = q11EdgeS002G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082E0AtanH5_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 5 1 = q11EdgeS002G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5532624253851750601569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH6)) = q11EdgeS002G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 5 0 q11EdgeS002G012082E0AtanH6 q11EdgeS002G012082E0AtanH5 q11EdgeS002G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6d0cfc8a0d0070c : q11EdgeS002G012082E0AtanH4 = N3.frac (13248390397476255166353815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanH4_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 4 2 = q11EdgeS002G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH4 = N3.frac (13248390397476255166353815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6d0cfc8a0d0070c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5532624253851750601569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5532624253851750601569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH5) = N3.frac (-5532624253851750601569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5532624253851750601569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248390397476255166353815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH5)) = N3.frac (13248390397476255166353815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248390397476255166353815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248390397476255166353815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH5)) = q11EdgeS002G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 4 1 q11EdgeS002G012082E0AtanH5 q11EdgeS002G012082E0AtanH4 q11EdgeS002G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_574ae12afa164f27 : q11EdgeS002G012082E0AtanH3 = N3.frac (16019508170388485839494866581141571793141720533831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanH3_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 3 3 = q11EdgeS002G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH3 = N3.frac (16019508170388485839494866581141571793141720533831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_574ae12afa164f27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH4 = N3.frac (13248390397476255166353815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6d0cfc8a0d0070c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5532624253851750601569 : Int) * (13248390397476255166353815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8144262893063751535095225533934489010505348415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH4) = N3.frac (-8144262893063751535095225533934489010505348415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8144262893063751535095225533934489010505348415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16019508170388485839494866581141571793141720533831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH4)) = N3.frac (16019508170388485839494866581141571793141720533831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16019508170388485839494866581141571793141720533831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16019508170388485839494866581141571793141720533831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH4)) = q11EdgeS002G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 3 2 q11EdgeS002G012082E0AtanH4 q11EdgeS002G012082E0AtanH3 q11EdgeS002G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31b2ceb56e293a05 : q11EdgeS002G012082E0AtanH2 = N3.frac (135604074390744255283371386219794506503122003508336738974881651329200818557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanH2_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 2 4 = q11EdgeS002G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH2 = N3.frac (135604074390744255283371386219794506503122003508336738974881651329200818557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31b2ceb56e293a05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH3 = N3.frac (16019508170388485839494866581141571793141720533831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_574ae12afa164f27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5532624253851750601569 : Int) * (16019508170388485839494866581141571793141720533831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-88629919438267618908504267482043843118851310217184160096405234066180839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH3) = N3.frac (-88629919438267618908504267482043843118851310217184160096405234066180839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-88629919438267618908504267482043843118851310217184160096405234066180839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135604074390744255283371386219794506503122003508336738974881651329200818557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH3)) = N3.frac (135604074390744255283371386219794506503122003508336738974881651329200818557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135604074390744255283371386219794506503122003508336738974881651329200818557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135604074390744255283371386219794506503122003508336738974881651329200818557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH3)) = q11EdgeS002G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 2 3 q11EdgeS002G012082E0AtanH3 q11EdgeS002G012082E0AtanH2 q11EdgeS002G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec05daf909f9d804 : q11EdgeS002G012082E0AtanH1 = N3.frac (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanH1_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 1 5 = q11EdgeS002G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH1 = N3.frac (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec05daf909f9d804
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH2 = N3.frac (135604074390744255283371386219794506503122003508336738974881651329200818557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31b2ceb56e293a05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5532624253851750601569 : Int) * (135604074390744255283371386219794506503122003508336738974881651329200818557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-750246390895348717438727765609107560130490424597770578808186927877105310756137568582931968515933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH2) = N3.frac (-750246390895348717438727765609107560130490424597770578808186927877105310756137568582931968515933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-750246390895348717438727765609107560130490424597770578808186927877105310756137568582931968515933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH2)) = N3.frac (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH2)) = q11EdgeS002G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 1 4 q11EdgeS002G012082E0AtanH2 q11EdgeS002G012082E0AtanH1 q11EdgeS002G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7648e38eb79580bd : q11EdgeS002G012082E0AtanH0 = N3.frac (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanH0_exact : hsum (-q11EdgeS002G012082E0AtanDown ^ 2) 0 6 = q11EdgeS002G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge8 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (-5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E0AtanH0 = N3.frac (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7648e38eb79580bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E0AtanH1 = N3.frac (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec05daf909f9d804
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5532624253851750601569 : Int) * (820104269656864335569767173578450241441649769833518004693186458227923278493278199053091607565033961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1512442924330314638644521343045055092806163678825149323448400190706664621162100801242508229537136290103346360190554961603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH1) = N3.frac (-1512442924330314638644521343045055092806163678825149323448400190706664621162100801242508229537136290103346360190554961603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1512442924330314638644521343045055092806163678825149323448400190706664621162100801242508229537136290103346360190554961603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH1)) = N3.frac (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082E0AtanDown ^ 2)) * q11EdgeS002G012082E0AtanH1)) = q11EdgeS002G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E0AtanDown ^ 2) 0 5 q11EdgeS002G012082E0AtanH1 q11EdgeS002G012082E0AtanH0 q11EdgeS002G012082E0AtanH1_exact hBridge33
theorem q11EdgeS002G012082E0AtanP0_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_36a964feca54b683 : q11EdgeS002G012082E0AtanP1 = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP1_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP1 = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36a964feca54b683
  have hBridge2 : q11EdgeS002G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP0 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5532624253851750601569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5532624253851750601569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP0 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 0 q11EdgeS002G012082E0AtanP0 q11EdgeS002G012082E0AtanP1 q11EdgeS002G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_14cbf69334386a2b : q11EdgeS002G012082E0AtanP2 = N3.frac (30609931134308640081221457593187153385261761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP2_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP2 = N3.frac (30609931134308640081221457593187153385261761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14cbf69334386a2b
  have hBridge2 : q11EdgeS002G012082E0AtanP1 = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36a964feca54b683
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5532624253851750601569 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30609931134308640081221457593187153385261761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP1 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (30609931134308640081221457593187153385261761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30609931134308640081221457593187153385261761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30609931134308640081221457593187153385261761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP1 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 1 q11EdgeS002G012082E0AtanP1 q11EdgeS002G012082E0AtanP2 q11EdgeS002G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1dea098ed0272654 : q11EdgeS002G012082E0AtanP3 = N3.frac (169353247402407809758446772868172933912638452433988912750282303009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP3_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP3 = N3.frac (169353247402407809758446772868172933912638452433988912750282303009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dea098ed0272654
  have hBridge2 : q11EdgeS002G012082E0AtanP2 = N3.frac (30609931134308640081221457593187153385261761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14cbf69334386a2b
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30609931134308640081221457593187153385261761 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (169353247402407809758446772868172933912638452433988912750282303009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP2 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (169353247402407809758446772868172933912638452433988912750282303009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169353247402407809758446772868172933912638452433988912750282303009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (169353247402407809758446772868172933912638452433988912750282303009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP2 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 2 q11EdgeS002G012082E0AtanP2 q11EdgeS002G012082E0AtanP3 q11EdgeS002G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3176044a43e650c : q11EdgeS002G012082E0AtanP4 = N3.frac (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP4_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP4 = N3.frac (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3176044a43e650c
  have hBridge2 : q11EdgeS002G012082E0AtanP3 = N3.frac (169353247402407809758446772868172933912638452433988912750282303009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dea098ed0272654
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169353247402407809758446772868172933912638452433988912750282303009 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP3 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP3 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 3 q11EdgeS002G012082E0AtanP3 q11EdgeS002G012082E0AtanP4 q11EdgeS002G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7b61c71f4c17f54 : q11EdgeS002G012082E0AtanP5 = N3.frac (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP5_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP5 = N3.frac (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b61c71f4c17f54
  have hBridge2 : q11EdgeS002G012082E0AtanP4 = N3.frac (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3176044a43e650c
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (936967884047117429218857225760856693332762689150687422967964050921617483139490488821121 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP4 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP4 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 4 q11EdgeS002G012082E0AtanP4 q11EdgeS002G012082E0AtanP5 q11EdgeS002G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a0304a3d09ccc31 : q11EdgeS002G012082E0AtanP6 = N3.frac (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanP6_exact : (q11EdgeS002G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G012082E0AtanP6 = N3.frac (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a0304a3d09ccc31
  have hBridge2 : q11EdgeS002G012082E0AtanP5 = N3.frac (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b61c71f4c17f54
  have hBridge3 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74381612337 : Int) * (74381612337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5532624253851750601569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E0AtanDown ^ 2) = (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanDown) := pow_two q11EdgeS002G012082E0AtanDown
  have hBridge10 : (q11EdgeS002G012082E0AtanDown ^ 2) = N3.frac (5532624253851750601569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5183891240359236642523225640866358539390758385767573979915443312363913616994017500645128161841156681382938849 : Int) * (5532624253851750601569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E0AtanP5 * (q11EdgeS002G012082E0AtanDown ^ 2)) = N3.frac (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E0AtanP5 * (q11EdgeS002G012082E0AtanDown ^ 2)) = q11EdgeS002G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E0AtanDown ^ 2) 5 q11EdgeS002G012082E0AtanP5 q11EdgeS002G012082E0AtanP6 q11EdgeS002G012082E0AtanP5_exact hBridge19
def q11EdgeS002G012082E0AtanSeries : QI := ⟨((1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Rat) / (5005 * 2 ^ 520)), ((1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G012082E0AtanShifted : QI := ⟨((1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Rat) / (5005 * 2 ^ 520)), ((1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G012082E0AtanPositive : QI := ⟨((492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G012082E0AtanValue : QI := ⟨((1652840371925 : Rat) / 1099511627776), ((1652840371927 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8b1af7f7e820e3d8 : q11EdgeS002G012082E0AtanSeries.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1862420dcbd2578 : q11EdgeS002G012082E0AtanSeries.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanSeries_exact : atser q11EdgeS002G012082E0AtanRatio = q11EdgeS002G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082E0AtanRatio q11EdgeS002G012082E0AtanDown q11EdgeS002G012082E0AtanUp q11EdgeS002G012082E0AtanH0 q11EdgeS002G012082E0AtanP6 q11EdgeS002G012082E0AtanSeries
    q11EdgeS002G012082E0AtanDown_exact q11EdgeS002G012082E0AtanUp_exact q11EdgeS002G012082E0AtanH0_exact q11EdgeS002G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0AtanDown = N3.frac (74381612337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082E0AtanUp = N3.frac (37190806169) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082E0AtanH0 = N3.frac (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7648e38eb79580bd
  have hBridge7 : q11EdgeS002G012082E0AtanP6 = N3.frac (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a0304a3d09ccc31
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74381612337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74381612337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (74381612337 : Int) * (992653760139129492378884359878114516524130566560425903116355452077442669855321759131170952783315928812719374849317229988157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (73835187171534113086769772381006310538590060507869775011213871440720721971520818964095647742803536578344781214810901990113765075092909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) = N3.frac (73835187171534113086769772381006310538590060507869775011213871440720721971520818964095647742803536578344781214810901990113765075092909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74381612337 : Int) * (28680522405741147563434538678383468432489212125421328460088579064437933604437335578697484282144294346429549450384006624488890454081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) = N3.frac (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat)) = N3.frac (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((73835187171534113086769772381006310538590060507869775011213871440720721971520818964095647742803536578344781214810901990113765075092909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) - ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat))) = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((73835187171534113086769772381006310538590060507869775011213871440720721971520818964095647742803536578344781214810901990113765075092909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2133303499206480661232899972251951470774889632247649076309853864652196520162602998023853831271607633172543527300034596527572580518712841597297 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160396434180704428291758731197085018631214962371542569193613577139014187300262545189325633200271991031925662931358173826358075200738933329135373073191704337137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) + ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat))) = N3.frac (1160396434180704428291758731197085018631214962371542569193613577139014187300262545189325633200271991031925662931358173826358075200738933329135373073191704337137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37190806169 : Int) * 1099511627776 - (74381612337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082E0AtanUp - q11EdgeS002G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1160396434180704428291758731197085018631214962371542569193613577139014187300262545189325633200271991031925662931358173826358075200738933329135373073191704337137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) + ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G012082E0AtanUp - q11EdgeS002G012082E0AtanDown)) = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082E0AtanSeries.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b1af7f7e820e3d8
  have hBridge52 : q11EdgeS002G012082E0AtanSeries.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1862420dcbd2578
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) - ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat))) = q11EdgeS002G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanH0) + ((q11EdgeS002G012082E0AtanDown * q11EdgeS002G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G012082E0AtanUp - q11EdgeS002G012082E0AtanDown)) = q11EdgeS002G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c800c0b6d059ad9e : q11EdgeS002G012082E0AtanShifted.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc62e9b2e368b3ae : q11EdgeS002G012082E0AtanShifted.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanShifted_exact : atanS q11EdgeS002G012082E0AtanReduced = q11EdgeS002G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082E0AtanReduced q11EdgeS002G012082E0AtanRatio q11EdgeS002G012082E0AtanIndex q11EdgeS002G012082E0AtanSeries q11EdgeS002G012082E0AtanShifted
    q11EdgeS002G012082E0AtanIndex_exact q11EdgeS002G012082E0AtanRatio_exact q11EdgeS002G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0AtanSeries.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b1af7f7e820e3d8
  have hBridge5 : q11EdgeS002G012082E0AtanSeries.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1862420dcbd2578
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082E0AtanSeries.lo) = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082E0AtanSeries.hi) = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082E0AtanShifted.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c800c0b6d059ad9e
  have hBridge17 : q11EdgeS002G012082E0AtanShifted.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc62e9b2e368b3ae
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082E0AtanSeries.lo) = q11EdgeS002G012082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082E0AtanSeries.hi) = q11EdgeS002G012082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39177a414b95ee52 : q11EdgeS002G012082E0AtanPositive.lo = N3.frac (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73a95f0ca075c6ec : q11EdgeS002G012082E0AtanPositive.hi = N3.frac (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E0AtanPositive_exact : atanP q11EdgeS002G012082E0AtanMagnitude = q11EdgeS002G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082E0AtanMagnitude q11EdgeS002G012082E0AtanReduced q11EdgeS002G012082E0AtanShifted q11EdgeS002G012082E0AtanPositive
    q11EdgeS002G012082E0AtanReduced_exact q11EdgeS002G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0AtanMagnitude = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (3007051794881280822001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2803625696206280822000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082E0AtanShifted.lo = N3.frac (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c800c0b6d059ad9e
  have hBridge24 : q11EdgeS002G012082E0AtanShifted.hi = N3.frac (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc62e9b2e368b3ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1160396434196328779786090272315149912766329759731814302897651757749064267883187530742118560128974123077758440247013107616620715348330650447410210941149686668017 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082E0AtanShifted.hi) = N3.frac (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1160396434180702785648064342206975869298236328368910072528596746449225428712786762998005107995963512664475583793480630967842054174099607098248373664303674418447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082E0AtanShifted.lo) = N3.frac (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082E0AtanPositive.lo = N3.frac (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39177a414b95ee52
  have hBridge46 : q11EdgeS002G012082E0AtanPositive.hi = N3.frac (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a95f0ca075c6ec
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082E0AtanShifted.hi) = q11EdgeS002G012082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082E0AtanShifted.lo) = q11EdgeS002G012082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082E0AtanValue_exact : atanI q11EdgeS002G012082E0AtanArgument = q11EdgeS002G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082E0AtanArgument q11EdgeS002G012082E0AtanMagnitude q11EdgeS002G012082E0AtanPositive q11EdgeS002G012082E0AtanValue
    q11EdgeS002G012082E0AtanMagnitude_exact q11EdgeS002G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0AtanArgument = N3.frac (3007051794881280822001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (3007051794881280822001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007051794881280822001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082E0AtanPositive.lo = N3.frac (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39177a414b95ee52
  have hBridge10 : q11EdgeS002G012082E0AtanPositive.hi = N3.frac (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a95f0ca075c6ec
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1652840371925 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126098750346225263416577948548477095697106826705797761885794463490674100231744589911642182131967829292552651228620030494030927248381083371026208187477293048901416527748661248 rfl
  have hInt13 : (492564371776273475796081846170403228990417907683962736124586585553464007143900319044702633457168586915387281699185117286456253603117337889585072304603013476668115047731499923 : Int) * 1099511627776 < ((1652840371925 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201567649504178537771742340103965579439779042103113023541483002455748892788363333032173154109855176838251105852548732613991720131862044473611977424219244551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G012082E0AtanPositive.lo) = N3.frac (1652840371925) 1099511627776 := root129_rdn_cert (1652840371925 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1652840371927 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126133200882680099345527607645364796733461419457558253201400629876636747246446577945165265660258403650132198039674268392279856493284998943129622983362011327319828135344603135 rfl
  have hInt17 : (492564371776571517983275177141750242416756188649985421423508911078612054554969216135179099849977001026819669698859130934831422999909119269005378055482157511154405646200138861 : Int) * 1099511627776 ≤ (1652840371927 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201533198967723701842792681007077878403424449351352532225876836069786245773661344998650070581564602480671559041494494715742790886958128901508562628334526272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G012082E0AtanPositive.hi) = N3.frac (1652840371927) 1099511627776 := root129_rup_cert (1652840371927 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082E0AtanValue.lo = N3.frac (1652840371925) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082E0AtanValue.hi = N3.frac (1652840371927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652840371925 : Int) * 1099511627776 = (1652840371925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082E0AtanPositive.lo) = q11EdgeS002G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652840371927 : Int) * 1099511627776 = (1652840371927 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082E0AtanPositive.hi) = q11EdgeS002G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082E0 : EV := ⟨⟨((-30585678653 : Rat) / 549755813888), ((-61171356987 : Rat) / 1099511627776)⟩, ⟨((1924281571581 : Rat) / 2199023255552), ((962140785923 : Rat) / 1099511627776)⟩, ⟨((1652840371925 : Rat) / 1099511627776), ((1652840371927 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082E0AtU_exact : edge q11EdgeS002G012082E0U q11EdgeS002G012082Y = q11EdgeS002G012082E0 := by
  refine q11Edge082_exact q11EdgeS002G012082E0U q11EdgeS002G012082Y q11EdgeS002G012082E0LogArgument q11EdgeS002G012082E0AtanArgument q11EdgeS002G012082E0LogValue q11EdgeS002G012082E0AtanValue q11EdgeS002G012082E0
    q11EdgeS002G012082E0LogArgument_exact q11EdgeS002G012082E0AtanArgument_exact q11EdgeS002G012082E0LogValue_exact q11EdgeS002G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E0U = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (3007051794881280822001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007051794881280822001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082E0LogValue.lo = N3.frac (1924281571581) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082E0LogValue.hi = N3.frac (962140785923) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1924281571581 : Int) * (2199023255552 : Int) = (1924281571581 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) = N3.frac (1924281571581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (962140785923 : Int) * (1099511627776 : Int) = (962140785923 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) = N3.frac (962140785923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082E0AtanValue.lo = N3.frac (1652840371925) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082E0AtanValue.hi = N3.frac (1652840371927) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1924281571581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274741683971 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-274741683971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007051794881280822001 : Int) * (-274741683971 : Int) * (2762661393721603977761773322240000 : Int) = (-826162473913701171061901845845971 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-826162473913701171061901845845971) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1652840371925 : Int) * (4316658427690006215252770816 : Int) = (1050721464353871092810546875 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.lo) = N3.frac (1050721464353871092810546875) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-826162473913701171061901845845971 : Int) * 4316658427690006215252770816 + (1050721464353871092810546875 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-153700736727223671663151845845971 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.lo)) = N3.frac (-153700736727223671663151845845971) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((962140785923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-137370841853 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-137370841853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007051794881280822001 : Int) * (-137370841853 : Int) * (1381330696860801988880886661120000 : Int) = (-413081236558416222709181214007853 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-413081236558416222709181214007853) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1652840371927 : Int) * (4316658427690006215252770816 : Int) = (1050721464355142505927265625 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.hi) = N3.frac (1050721464355142505927265625) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (106256207450830922221606666240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-413081236558416222709181214007853 : Int) * 4316658427690006215252770816 + (1050721464355142505927265625 : Int) * 1381330696860801988880886661120000) * (106256207450830922221606666240000 : Int) = (-5911566766520816985573554923681 : Int) * 1381330696860801988880886661120000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.hi)) = N3.frac (-5911566766520816985573554923681) (106256207450830922221606666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-61171357306 : Int) * 2762661393721603977761773322240000 ≤ (-153700736727223671663151845845971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1516055891504862858159118304149504 rfl
  have hInt80 : (-153700736727223671663151845845971 : Int) * 1099511627776 < ((-61171357306 : Int)+1) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246605502216741119602655018090495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.lo))) = N3.frac (-61171357306) 1099511627776 := root129_rdn_cert (-61171357306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (106256207450830922221606666240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-61171356987 : Int)-1) * 106256207450830922221606666240000 < (-5911566766520816985573554923681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1955376449794544372171925356543 rfl
  have hInt84 : (-5911566766520816985573554923681 : Int) * 1099511627776 ≤ (-61171356987 : Int) * 106256207450830922221606666240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104300831001036377849434740883456 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.hi))) = N3.frac (-61171356987) 1099511627776 := root129_rup_cert (-61171356987 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082E0.g.lo = N3.frac (-30585678653) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-61171357306 : Int) * 549755813888 = (-30585678653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.lo))) = q11EdgeS002G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082E0.g.hi = N3.frac (-61171356987) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-61171356987 : Int) * 1099511627776 = (-61171356987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E0AtanValue.hi))) = q11EdgeS002G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082E0.l.lo = N3.frac (1924281571581) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1924281571581 : Int) * 2199023255552 = (1924281571581 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.lo) = q11EdgeS002G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082E0.l.hi = N3.frac (962140785923) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (962140785923 : Int) * 1099511627776 = (962140785923 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E0LogValue.hi) = q11EdgeS002G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082E0.a.lo = N3.frac (1652840371925) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652840371925 : Int) * 1099511627776 = (1652840371925 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082E0AtanValue.lo = q11EdgeS002G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082E0.a.hi = N3.frac (1652840371927) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652840371927 : Int) * 1099511627776 = (1652840371927 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082E0AtanValue.hi = q11EdgeS002G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082E0_exact : edge (q11EdgeS002G012082X) q11EdgeS002G012082Y = q11EdgeS002G012082E0 := by
  rw [q11EdgeS002G012082E0U_exact]
  exact q11EdgeS002G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
