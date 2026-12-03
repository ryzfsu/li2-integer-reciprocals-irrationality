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
def q11EdgeS002G012082F04U : Rat := ((8660460070741708924501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082F04LogArgument : Rat := ((75044950814533616785712867478824430118099001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082F04AtanArgument : Rat := ((89283093512801122933 : Rat) / 2097176275000000000)
theorem q11EdgeS002G012082F04U_exact : q11EdgeS002G012082X + frequencyEdge 4 = q11EdgeS002G012082F04U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 2 + (9 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (8660460070741708924501 : Int) * 1256312950191206245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G012082X + frequencyEdge 4) = N3.frac (8660460070741708924501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082F04U = N3.frac (8660460070741708924501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8660460070741708924501 : Int) * 1256312950191206245000 = (8660460070741708924501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X + frequencyEdge 4) = q11EdgeS002G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082F04LogArgument_exact : q11EdgeS002G012082F04U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082F04LogArgument := by
  have hBridge1 : q11EdgeS002G012082F04U = N3.frac (8660460070741708924501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8660460070741708924501 : Int) * (8660460070741708924501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (75003568636911485948957242478824430118099001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082F04U * q11EdgeS002G012082F04U) = N3.frac (75003568636911485948957242478824430118099001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04U ^ 2) = (q11EdgeS002G012082F04U * q11EdgeS002G012082F04U) := pow_two q11EdgeS002G012082F04U
  have hBridge8 : (q11EdgeS002G012082F04U ^ 2) = N3.frac (75003568636911485948957242478824430118099001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75003568636911485948957242478824430118099001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082F04U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082F04LogArgument = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 = (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082F04U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082F04AtanArgument_exact : q11EdgeS002G012082F04U / q11EdgeS002G012082Y = q11EdgeS002G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G012082F04U = N3.frac (8660460070741708924501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8660460070741708924501 : Int) * 251262590038241249 * (2097176275000000000 : Int) = (89283093512801122933 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082F04U / q11EdgeS002G012082Y) = N3.frac (89283093512801122933) (2097176275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082F04AtanArgument = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hInt10 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89283093512801122933 : Int) * 2097176275000000000 = (89283093512801122933 : Int) * 2097176275000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082F04U / q11EdgeS002G012082Y) = q11EdgeS002G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082F04LogK : Int := 6
def q11EdgeS002G012082F04LogDown : Rat := ((816856288515 : Rat) / 1099511627776)
def q11EdgeS002G012082F04LogUp : Rat := ((204214072129 : Rat) / 274877906944)
def q11EdgeS002G012082F04LogY : Rat := ((-282655339261 : Rat) / 1916367916291)
theorem q11EdgeS002G012082F04LogK_exact : logRed q11EdgeS002G012082F04LogArgument = q11EdgeS002G012082F04LogK := by
  have hBridge1 : q11EdgeS002G012082F04LogArgument = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (83330017203472033926969200942401632901001 : Int) * 75044950814533616785712867478824430118099001 + (-3962116815076156498237731941585037533392278 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082F04LogArgument.num = (75044950814533616785712867478824430118099001 : Int) ∧ q11EdgeS002G012082F04LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (83330017203472033926969200942401632901001) (-3962116815076156498237731941585037533392278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75044950814533616785712867478824430118099001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75044950814533616785712867478824430118099001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75044950814533616785712867478824430118099001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75044950814533616785712867478824430118099001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (75044950814533616785712867478824430118099001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50506311322180232430889770500064000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50506311322180232430889770500064000799999999 rfl
  have hInt41 : (4 : Int) * 50506311322180232430889770500064000800000000 < (75044950814533616785712867478824430118099001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23109607154879920633579520436217287154297002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75044950814533616785712867478824430118099001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G012082F04LogDown_exact : rdn (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK) = q11EdgeS002G012082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogArgument = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101012622644360464861779541000128001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75044950814533616785712867478824430118099001 : Int) * 1 * (101012622644360464861779541000128001600000000 : Int) = (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK) = N3.frac (75044950814533616785712867478824430118099001) (101012622644360464861779541000128001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101012622644360464861779541000128001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816856288515 : Int) * 101012622644360464861779541000128001600000000 ≤ (75044950814533616785712867478824430118099001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19179947538443562665991843166610884229451776 rfl
  have hInt18 : (75044950814533616785712867478824430118099001 : Int) * 1099511627776 < ((816856288515 : Int)+1) * 101012622644360464861779541000128001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81832675105916902195787697833517117370548223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK)) = N3.frac (816856288515) 1099511627776 := root129_rdn_cert (816856288515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F04LogDown = N3.frac (816856288515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816856288515 : Int) * 1099511627776 = (816856288515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK)) = q11EdgeS002G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F04LogUp_exact : rup (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK) = q11EdgeS002G012082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogArgument = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101012622644360464861779541000128001600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75044950814533616785712867478824430118099001 : Int) * 1 * (101012622644360464861779541000128001600000000 : Int) = (75044950814533616785712867478824430118099001 : Int) * 1578322228818132263465305328127000025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK) = N3.frac (75044950814533616785712867478824430118099001) (101012622644360464861779541000128001600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101012622644360464861779541000128001600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816856288516 : Int)-1) * 101012622644360464861779541000128001600000000 < (75044950814533616785712867478824430118099001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19179947538443562665991843166610884229451775 rfl
  have hInt18 : (75044950814533616785712867478824430118099001 : Int) * 1099511627776 ≤ (816856288516 : Int) * 101012622644360464861779541000128001600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81832675105916902195787697833517117370548224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK)) = N3.frac (816856288516) 1099511627776 := root129_rup_cert (816856288516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F04LogUp = N3.frac (204214072129) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816856288516 : Int) * 274877906944 = (204214072129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082F04LogArgument / pow2z q11EdgeS002G012082F04LogK)) = q11EdgeS002G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F04LogY_exact : logCoordinate q11EdgeS002G012082F04LogDown = q11EdgeS002G012082F04LogY := by
  have hBridge1 : q11EdgeS002G012082F04LogDown = N3.frac (816856288515) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816856288515 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282655339261 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082F04LogDown - (1 : Rat)) = N3.frac (-282655339261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816856288515 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916367916291 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082F04LogDown + (1 : Rat)) = N3.frac (1916367916291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282655339261 : Int) * 1099511627776 * (1916367916291 : Int) = (-282655339261 : Int) * 1099511627776 * (1916367916291 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082F04LogDown - (1 : Rat)) / (q11EdgeS002G012082F04LogDown + (1 : Rat))) = N3.frac (-282655339261) (1916367916291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082F04LogDown = ((q11EdgeS002G012082F04LogDown - (1 : Rat)) / (q11EdgeS002G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082F04LogDown = N3.frac (-282655339261) (1916367916291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt23 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282655339261 : Int) * 1916367916291 = (-282655339261 : Int) * 1916367916291 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082F04LogDown = q11EdgeS002G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082F04LogH0 : Rat := ((2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348 : Rat) / 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465)
def q11EdgeS002G012082F04LogH1 : Rat := ((212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123 : Rat) / 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265)
def q11EdgeS002G012082F04LogH2 : Rat := ((34867250455728298177198052950571699026665753165392022830457024998716952461408 : Rat) / 171623433747030937856956864956706296127467089166400965345715212613651062220065)
def q11EdgeS002G012082F04LogH3 : Rat := ((1358208198765978519861366847420006671571192060317599 : Rat) / 9346495471261353372091163874795297414195377085122373)
def q11EdgeS002G012082F04LogH4 : Rat := ((41116172263799360087398580 : Rat) / 363574133068361409136471419)
def q11EdgeS002G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F04LogP1 : Rat := ((79894040812751008026121 : Rat) / 3672465990589509183196681)
def q11EdgeS002G012082F04LogP2 : Rat := ((6383057757389523751122665485155802160618306641 : Rat) / 13487006452036584952512501983831598000281929415761)
def q11EdgeS002G012082F04LogP3 : Rat := ((509968276979025532760431010223316318662787803737180973963354915769561 : Rat) / 49530572509965638631156382382887819950206952140375458974232384592684289241)
def q11EdgeS002G012082F04LogP4 : Rat := ((40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881 : Rat) / 181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121)
def q11EdgeS002G012082F04LogP5 : Rat := ((3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601 : Rat) / 668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401)
def q11EdgeS002G012082F04LogP6 : Rat := ((260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721 : Rat) / 2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081)
theorem q11EdgeS002G012082F04LogH6_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 6 0 = q11EdgeS002G012082F04LogH6 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082F04LogH5_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 5 1 = q11EdgeS002G012082F04LogH5 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3672465990589509183196681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH6)) = q11EdgeS002G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 5 0 q11EdgeS002G012082F04LogH6 q11EdgeS002G012082F04LogH5 q11EdgeS002G012082F04LogH6_exact hBridge32
theorem q11EdgeS002G012082F04LogH4_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 4 2 = q11EdgeS002G012082F04LogH4 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH4 = N3.frac (41116172263799360087398580) (363574133068361409136471419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40397125896484601015163491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (1 : Int) * (40397125896484601015163491 : Int) = (79894040812751008026121 : Int) * 3672465990589509183196681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH5) = N3.frac (79894040812751008026121) (40397125896484601015163491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40397125896484601015163491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363574133068361409136471419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40397125896484601015163491 + (79894040812751008026121 : Int) * 9) * (363574133068361409136471419 : Int) = (41116172263799360087398580 : Int) * 9 * 40397125896484601015163491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH5)) = N3.frac (41116172263799360087398580) (363574133068361409136471419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363574133068361409136471419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363574133068361409136471419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41116172263799360087398580 : Int) * 363574133068361409136471419 = (41116172263799360087398580 : Int) * 363574133068361409136471419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH5)) = q11EdgeS002G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 4 1 q11EdgeS002G012082F04LogH5 q11EdgeS002G012082F04LogH4 q11EdgeS002G012082F04LogH5_exact hBridge32
theorem q11EdgeS002G012082F04LogH3_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 3 3 = q11EdgeS002G012082F04LogH3 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH3 = N3.frac (1358208198765978519861366847420006671571192060317599) (9346495471261353372091163874795297414195377085122373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH4 = N3.frac (41116172263799360087398580) (363574133068361409136471419) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363574133068361409136471419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1335213638751621910298737696399328202027911012160339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (41116172263799360087398580 : Int) * (1335213638751621910298737696399328202027911012160339 : Int) = (3284937144908087080375593002954067077611578308180 : Int) * 3672465990589509183196681 * 363574133068361409136471419 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH4) = N3.frac (3284937144908087080375593002954067077611578308180) (1335213638751621910298737696399328202027911012160339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1335213638751621910298737696399328202027911012160339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9346495471261353372091163874795297414195377085122373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1335213638751621910298737696399328202027911012160339 + (3284937144908087080375593002954067077611578308180 : Int) * 7) * (9346495471261353372091163874795297414195377085122373 : Int) = (1358208198765978519861366847420006671571192060317599 : Int) * 7 * 1335213638751621910298737696399328202027911012160339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH4)) = N3.frac (1358208198765978519861366847420006671571192060317599) (9346495471261353372091163874795297414195377085122373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9346495471261353372091163874795297414195377085122373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9346495471261353372091163874795297414195377085122373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1358208198765978519861366847420006671571192060317599 : Int) * 9346495471261353372091163874795297414195377085122373 = (1358208198765978519861366847420006671571192060317599 : Int) * 9346495471261353372091163874795297414195377085122373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH4)) = q11EdgeS002G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 3 2 q11EdgeS002G012082F04LogH4 q11EdgeS002G012082F04LogH3 q11EdgeS002G012082F04LogH4_exact hBridge32
theorem q11EdgeS002G012082F04LogH2_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 2 4 = q11EdgeS002G012082F04LogH2 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH2 = N3.frac (34867250455728298177198052950571699026665753165392022830457024998716952461408) (171623433747030937856956864956706296127467089166400965345715212613651062220065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH3 = N3.frac (1358208198765978519861366847420006671571192060317599) (9346495471261353372091163874795297414195377085122373) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9346495471261353372091163874795297414195377085122373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34324686749406187571391372991341259225493417833280193069143042522730212444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (1358208198765978519861366847420006671571192060317599 : Int) * (34324686749406187571391372991341259225493417833280193069143042522730212444013 : Int) = (108512741264422121161335991846087960234467066422365952262796495197348003479 : Int) * 3672465990589509183196681 * 9346495471261353372091163874795297414195377085122373 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH3) = N3.frac (108512741264422121161335991846087960234467066422365952262796495197348003479) (34324686749406187571391372991341259225493417833280193069143042522730212444013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34324686749406187571391372991341259225493417833280193069143042522730212444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171623433747030937856956864956706296127467089166400965345715212613651062220065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34324686749406187571391372991341259225493417833280193069143042522730212444013 + (108512741264422121161335991846087960234467066422365952262796495197348003479 : Int) * 5) * (171623433747030937856956864956706296127467089166400965345715212613651062220065 : Int) = (34867250455728298177198052950571699026665753165392022830457024998716952461408 : Int) * 5 * 34324686749406187571391372991341259225493417833280193069143042522730212444013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH3)) = N3.frac (34867250455728298177198052950571699026665753165392022830457024998716952461408) (171623433747030937856956864956706296127467089166400965345715212613651062220065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171623433747030937856956864956706296127467089166400965345715212613651062220065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171623433747030937856956864956706296127467089166400965345715212613651062220065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34867250455728298177198052950571699026665753165392022830457024998716952461408 : Int) * 171623433747030937856956864956706296127467089166400965345715212613651062220065 = (34867250455728298177198052950571699026665753165392022830457024998716952461408 : Int) * 171623433747030937856956864956706296127467089166400965345715212613651062220065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH3)) = q11EdgeS002G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 2 3 q11EdgeS002G012082F04LogH3 q11EdgeS002G012082F04LogH2 q11EdgeS002G012082F04LogH3_exact hBridge32
theorem q11EdgeS002G012082F04LogH1_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 1 5 = q11EdgeS002G012082F04LogH1 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH1 = N3.frac (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123) (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH2 = N3.frac (34867250455728298177198052950571699026665753165392022830457024998716952461408) (171623433747030937856956864956706296127467089166400965345715212613651062220065) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171623433747030937856956864956706296127467089166400965345715212613651062220065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (34867250455728298177198052950571699026665753165392022830457024998716952461408 : Int) * (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) = (2785685530938367838693389497151452372805507651343050002224540182574657345372598978008918614508438368 : Int) * 3672465990589509183196681 * 171623433747030937856956864956706296127467089166400965345715212613651062220065 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH2) = N3.frac (2785685530938367838693389497151452372805507651343050002224540182574657345372598978008918614508438368) (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 + (2785685530938367838693389497151452372805507651343050002224540182574657345372598978008918614508438368 : Int) * 3) * (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) = (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123 : Int) * 3 * 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH2)) = N3.frac (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123) (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123 : Int) * 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 = (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123 : Int) * 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH2)) = q11EdgeS002G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 1 4 q11EdgeS002G012082F04LogH2 q11EdgeS002G012082F04LogH1 q11EdgeS002G012082F04LogH2_exact hBridge32
theorem q11EdgeS002G012082F04LogH0_exact : hsum (q11EdgeS002G012082F04LogY ^ 2) 0 6 = q11EdgeS002G012082F04LogH0 := by
  have hBridge1 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt2 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge6 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge8 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F04LogH0 = N3.frac (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348) (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F04LogH1 = N3.frac (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123) (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265) := rfl
  have hInt19 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79894040812751008026121 : Int) * (212879426738992692173059881788853085426973834973181094854833623264225767856795250363958314922974973123 : Int) * (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) = (17007797608080120378321220092171257441729750167190455528092443043561088425176366242857280835895595480074193828594187256945883 : Int) * 3672465990589509183196681 * 630281223624162973003099476875104899162504981965514134557827249244953331534267954157848188925399604265 := rfl
  have hBridge23 : ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH1) = N3.frac (17007797608080120378321220092171257441729750167190455528092443043561088425176366242857280835895595480074193828594187256945883) (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 + (17007797608080120378321220092171257441729750167190455528092443043561088425176366242857280835895595480074193828594187256945883 : Int) * 1) * (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) = (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348 : Int) * 1 * 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH1)) = N3.frac (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348) (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348 : Int) * 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 = (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348 : Int) * 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F04LogY ^ 2) * q11EdgeS002G012082F04LogH1)) = q11EdgeS002G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 0 5 q11EdgeS002G012082F04LogH1 q11EdgeS002G012082F04LogH0 q11EdgeS002G012082F04LogH1_exact hBridge32
theorem q11EdgeS002G012082F04LogP0_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F04LogP0 := by
  have hBridge1 : q11EdgeS002G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082F04LogP1_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F04LogP1 := by
  have hBridge1 : q11EdgeS002G012082F04LogP1 = N3.frac (79894040812751008026121) (3672465990589509183196681) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79894040812751008026121 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP0 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79894040812751008026121 : Int) * 3672465990589509183196681 = (79894040812751008026121 : Int) * 3672465990589509183196681 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP0 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 0 q11EdgeS002G012082F04LogP0 q11EdgeS002G012082F04LogP1 q11EdgeS002G012082F04LogP0_exact hBridge19
theorem q11EdgeS002G012082F04LogP2_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F04LogP2 := by
  have hBridge1 : q11EdgeS002G012082F04LogP2 = N3.frac (6383057757389523751122665485155802160618306641) (13487006452036584952512501983831598000281929415761) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP1 = N3.frac (79894040812751008026121) (3672465990589509183196681) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13487006452036584952512501983831598000281929415761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79894040812751008026121 : Int) * (79894040812751008026121 : Int) * (13487006452036584952512501983831598000281929415761 : Int) = (6383057757389523751122665485155802160618306641 : Int) * 3672465990589509183196681 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP1 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (6383057757389523751122665485155802160618306641) (13487006452036584952512501983831598000281929415761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13487006452036584952512501983831598000281929415761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13487006452036584952512501983831598000281929415761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6383057757389523751122665485155802160618306641 : Int) * 13487006452036584952512501983831598000281929415761 = (6383057757389523751122665485155802160618306641 : Int) * 13487006452036584952512501983831598000281929415761 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP1 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 1 q11EdgeS002G012082F04LogP1 q11EdgeS002G012082F04LogP2 q11EdgeS002G012082F04LogP1_exact hBridge19
theorem q11EdgeS002G012082F04LogP3_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F04LogP3 := by
  have hBridge1 : q11EdgeS002G012082F04LogP3 = N3.frac (509968276979025532760431010223316318662787803737180973963354915769561) (49530572509965638631156382382887819950206952140375458974232384592684289241) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP2 = N3.frac (6383057757389523751122665485155802160618306641) (13487006452036584952512501983831598000281929415761) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (13487006452036584952512501983831598000281929415761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49530572509965638631156382382887819950206952140375458974232384592684289241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6383057757389523751122665485155802160618306641 : Int) * (79894040812751008026121 : Int) * (49530572509965638631156382382887819950206952140375458974232384592684289241 : Int) = (509968276979025532760431010223316318662787803737180973963354915769561 : Int) * 13487006452036584952512501983831598000281929415761 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP2 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (509968276979025532760431010223316318662787803737180973963354915769561) (49530572509965638631156382382887819950206952140375458974232384592684289241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49530572509965638631156382382887819950206952140375458974232384592684289241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49530572509965638631156382382887819950206952140375458974232384592684289241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (509968276979025532760431010223316318662787803737180973963354915769561 : Int) * 49530572509965638631156382382887819950206952140375458974232384592684289241 = (509968276979025532760431010223316318662787803737180973963354915769561 : Int) * 49530572509965638631156382382887819950206952140375458974232384592684289241 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP2 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 2 q11EdgeS002G012082F04LogP2 q11EdgeS002G012082F04LogP3 q11EdgeS002G012082F04LogP2_exact hBridge19
theorem q11EdgeS002G012082F04LogP4_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F04LogP4 := by
  have hBridge1 : q11EdgeS002G012082F04LogP4 = N3.frac (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881) (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP3 = N3.frac (509968276979025532760431010223316318662787803737180973963354915769561) (49530572509965638631156382382887819950206952140375458974232384592684289241) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (49530572509965638631156382382887819950206952140375458974232384592684289241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (509968276979025532760431010223316318662787803737180973963354915769561 : Int) * (79894040812751008026121 : Int) * (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 : Int) = (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881 : Int) * 49530572509965638631156382382887819950206952140375458974232384592684289241 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP3 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881) (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881 : Int) * 181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 = (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881 : Int) * 181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP3 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 3 q11EdgeS002G012082F04LogP3 q11EdgeS002G012082F04LogP4 q11EdgeS002G012082F04LogP3_exact hBridge19
theorem q11EdgeS002G012082F04LogP5_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F04LogP5 := by
  have hBridge1 : q11EdgeS002G012082F04LogP5 = N3.frac (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601) (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP4 = N3.frac (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881) (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40743426334170576251430263519768494910591376817363731358357920063247304390802592222304702881 : Int) * (79894040812751008026121 : Int) * (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 : Int) = (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601 : Int) * 181899343037276471285165794191949465847764785560032939266328210460303991784781516351471338795209121 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP4 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601) (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601 : Int) * 668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 = (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601 : Int) * 668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP4 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 4 q11EdgeS002G012082F04LogP4 q11EdgeS002G012082F04LogP5 q11EdgeS002G012082F04LogP4_exact hBridge19
theorem q11EdgeS002G012082F04LogP6_exact : (q11EdgeS002G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F04LogP6 := by
  have hBridge1 : q11EdgeS002G012082F04LogP6 = N3.frac (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721) (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081) := rfl
  have hBridge2 : q11EdgeS002G012082F04LogP5 = N3.frac (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601) (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401) := rfl
  have hBridge3 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hInt4 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge8 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge10 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge9.trans hBridge8
  have hInt11 : (668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3255156966393538209389959262424602662787665961727414887673663917842849449890295561992216419845991101112075191954601 : Int) * (79894040812751008026121 : Int) * (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 : Int) = (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721 : Int) * 668019151014972476159900706501629566127062660845533106739395346361743256176996077271635691131252695008898457620438668127401 * 3672465990589509183196681 := rfl
  have hBridge15 : (q11EdgeS002G012082F04LogP5 * (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721) (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721 : Int) * 2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 = (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721 : Int) * 2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 := rfl
  have hBridge19 : (q11EdgeS002G012082F04LogP5 * (q11EdgeS002G012082F04LogY ^ 2)) = q11EdgeS002G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04LogY ^ 2) 5 q11EdgeS002G012082F04LogP5 q11EdgeS002G012082F04LogP6 q11EdgeS002G012082F04LogP5_exact hBridge19
def q11EdgeS002G012082F04LogPositive : QI := ⟨((4246011404231 : Rat) / 1099511627776), ((265375712769 : Rat) / 68719476736)⟩
theorem q11EdgeS002G012082F04LogPositive_exact : logPos q11EdgeS002G012082F04LogArgument q11EdgeS002G012082F04LogK = q11EdgeS002G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082F04LogArgument q11EdgeS002G012082F04LogK q11EdgeS002G012082F04LogDown q11EdgeS002G012082F04LogUp q11EdgeS002G012082F04LogY q11EdgeS002G012082F04LogH0 q11EdgeS002G012082F04LogP6 q11EdgeS002G012082F04LogPositive
    q11EdgeS002G012082F04LogDown_exact q11EdgeS002G012082F04LogUp_exact q11EdgeS002G012082F04LogY_exact q11EdgeS002G012082F04LogH0_exact q11EdgeS002G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04LogDown = N3.frac (816856288515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F04LogUp = N3.frac (204214072129) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G012082F04LogY = N3.frac (-282655339261) (1916367916291) := rfl
  have hBridge7 : q11EdgeS002G012082F04LogH0 = N3.frac (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348) (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465) := rfl
  have hBridge8 : q11EdgeS002G012082F04LogP6 = N3.frac (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721) (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816856288515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816856288514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916367916291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916367916290 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282655339261 : Int) * 1 < (0 : Int) * 1916367916291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282655339260 rfl
  have hBridge16 : q11EdgeS002G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082F04LogY) = N3.frac (282655339261) (1916367916291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282655339261) (1916367916291))
  have hInt18 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282655339261 : Int) * (2331694155874959750272377168120317704072001869996962670380097318187001471078467773989074950605686183685907349483414172318390348 : Int) * (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) = (-659065802681727764507958605611998834311576289735417900635838923294343166247990388208937451471007045685440505332847725969230138723367852828 : Int) * 1916367916291 * 2314686358266879629894055948028146446630272119829772214852004875143440382653291407746217669769790588205833155654819985061444465 := rfl
  have hBridge22 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0) = N3.frac (-659065802681727764507958605611998834311576289735417900635838923294343166247990388208937451471007045685440505332847725969230138723367852828) (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-659065802681727764507958605611998834311576289735417900635838923294343166247990388208937451471007045685440505332847725969230138723367852828 : Int) * (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) = (-1318131605363455529015917211223997668623152579470835801271677846588686332495980776417874902942014091370881010665695451938460277446735705656 : Int) * 1 * 4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) = N3.frac (-1318131605363455529015917211223997668623152579470835801271677846588686332495980776417874902942014091370881010665695451938460277446735705656) (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4701382507624299672198044911910072698186627580972213086624796902233653636807636160971205849310501551736973490288677564923373439857010716228611087383792268815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282655339261 : Int) * (260067643524956103162128040397891769306871759926841200648317705775952256224442120430184896243517200630671337159694737263083969076854132721 : Int) * (4701382507624299672198044911910072698186627580972213086624796902233653636807636160971205849310501551736973490288677564923373439857010716228611087383792268815571 : Int) = (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 1916367916291 * 2453277613164963823557897866233492305614597505105781165999762324828925386936199819665928753624424739342310034343147156367607240484627801109348356081 := rfl
  have hBridge32 : ((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) = N3.frac (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181) (4701382507624299672198044911910072698186627580972213086624796902233653636807636160971205849310501551736973490288677564923373439857010716228611087383792268815571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916367916291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282655339261 : Int) * (-282655339261 : Int) * (3672465990589509183196681 : Int) = (79894040812751008026121 : Int) * 1916367916291 * 1916367916291 := rfl
  have hBridge37 : (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) = N3.frac (79894040812751008026121) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082F04LogY ^ 2) = (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogY) := pow_two q11EdgeS002G012082F04LogY
  have hBridge39 : (q11EdgeS002G012082F04LogY ^ 2) = N3.frac (79894040812751008026121) (3672465990589509183196681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3672465990589509183196681 - (79894040812751008026121 : Int) * 1) * (3672465990589509183196681 : Int) = (3592571949776758175170560 : Int) * 1 * 3672465990589509183196681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2)) = N3.frac (3592571949776758175170560) (3672465990589509183196681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4701382507624299672198044911910072698186627580972213086624796902233653636807636160971205849310501551736973490288677564923373439857010716228611087383792268815571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3672465990589509183196681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4599104515968835584469137188261166235697036943312662620923580186405526945911229144383702694823689108984581753821466686507670798969245637118373778182913350696960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3592571949776758175170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 3672465990589509183196681 * (4599104515968835584469137188261166235697036943312662620923580186405526945911229144383702694823689108984581753821466686507670798969245637118373778182913350696960 : Int) = (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 4701382507624299672198044911910072698186627580972213086624796902233653636807636160971205849310501551736973490288677564923373439857010716228611087383792268815571 * (3592571949776758175170560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))) = N3.frac (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181) (4599104515968835584469137188261166235697036943312662620923580186405526945911229144383702694823689108984581753821466686507670798969245637118373778182913350696960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4599104515968835584469137188261166235697036943312662620923580186405526945911229144383702694823689108984581753821466686507670798969245637118373778182913350696960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * (2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 : Int) = (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 1 * 4599104515968835584469137188261166235697036943312662620923580186405526945911229144383702694823689108984581753821466686507670798969245637118373778182913350696960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2)))) = N3.frac (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181) (2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G012082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204214072129 : Int) * 1099511627776 - (816856288515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816856288515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816856288515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816856288515 : Int) = (1 : Int) * 1099511627776 * (816856288515 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) / q11EdgeS002G012082F04LogDown) = N3.frac (1) (816856288515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1318131605363455529015917211223997668623152579470835801271677846588686332495980776417874902942014091370881010665695451938460277446735705656 : Int) * 2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 - (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315) * (59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320 : Int) = (-17538824563156958052544408422149271851092094701328258955285112422858681034739469405799259931908676648318233426717019532199216848021747957926341390056947110543747 : Int) * 4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 * 2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) = N3.frac (-17538824563156958052544408422149271851092094701328258955285112422858681034739469405799259931908676648318233426717019532199216848021747957926341390056947110543747) (59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17538824563156958052544408422149271851092094701328258955285112422858681034739469405799259931908676648318233426717019532199216848021747957926341390056947110543747 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320) * (5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000 : Int) = (21736727973876470493647812435158495799069712016384717001658577389517892844374597010903804328731321490087805211095075289257361774088928782392943744435629208506593904862483166189 : Int) * 59021841288266723334020593916018300024778640772512503635185945725537595805860774019590851250237343565302132507375489143515108586771985676352463486680721333944320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogK : Rat) * L2.lo)) = N3.frac (21736727973876470493647812435158495799069712016384717001658577389517892844374597010903804328731321490087805211095075289257361774088928782392943744435629208506593904862483166189) (5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1318131605363455529015917211223997668623152579470835801271677846588686332495980776417874902942014091370881010665695451938460277446735705656 : Int) * 2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 + (73509508011355277259423816145387211482593384120741444109322814275014964238458086510652131112669438816151409967062032096293257890548637866864176059181 : Int) * 4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315) * (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) = (-52616473678150409923884512568496547866886653535665395711261154875740329705866103724675234473085601753603606702463741461670097601236082158634533938673758218517367 : Int) * 4435790673259103218418585270209273596147850420760492041001104545522408465842271756955433212353259131179435724713828438422904076994665279315 * 2299552257984417792234568594130583117848518471656331310461790093202763472955614572191851347411844554492290876910733343253835399484622818559186889091456675348480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) = N3.frac (-52616473678150409923884512568496547866886653535665395711261154875740329705866103724675234473085601753603606702463741461670097601236082158634533938673758218517367) (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816856288515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52616473678150409923884512568496547866886653535665395711261154875740329705866103724675234473085601753603606702463741461670097601236082158634533938673758218517367 : Int) * 816856288515 + (1 : Int) * 177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960) * (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) = (-52616473677933645327278791878065729237776482192915570810848099982058915617356712790250247845780720872661305163847659822184885701764652494457755660659184647306103 : Int) * 177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 * 816856288515 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) / q11EdgeS002G012082F04LogDown)) = N3.frac (-52616473677933645327278791878065729237776482192915570810848099982058915617356712790250247845780720872661305163847659822184885701764652494457755660659184647306103) (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52616473677933645327278791878065729237776482192915570810848099982058915617356712790250247845780720872661305163847659822184885701764652494457755660659184647306103 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960) * (16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000 : Int) = (65210183922729687362845829362090447813574966718705765332926519981780602719095531989037631464821245945773634295433479400047113858818581370515674768164976350275973191672587150393 : Int) * 177065523864800170002061781748054900074335922317537510905557837176612787417582322058772553750712030695906397522126467430545325760315957029057390460042164001832960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) / q11EdgeS002G012082F04LogDown)) + ((q11EdgeS002G012082F04LogK : Rat) * L2.hi)) = N3.frac (65210183922729687362845829362090447813574966718705765332926519981780602719095531989037631464821245945773634295433479400047113858818581370515674768164976350275973191672587150393) (16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246011404231 : Int) * 5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000 ≤ (21736727973876470493647812435158495799069712016384717001658577389517892844374597010903804328731321490087805211095075289257361774088928782392943744435629208506593904862483166189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2041158746915695985498335916406226165930080314987705618947599254079418416528731516025310203071469532343763398373124737219618399685697153950517346323094972748947489865716465664 rfl
  have hInt115 : (21736727973876470493647812435158495799069712016384717001658577389517892844374597010903804328731321490087805211095075289257361774088928782392943744435629208506593904862483166189 : Int) * 1099511627776 < ((4246011404231 : Int)+1) * 5628761414362594922449168578721837999799598767520189631956667492440948086343839075049481511138662678270543337571667589522848948170851295123335217159340032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3587602667446898936950832662315611833869518452532484013009068238361529669815107559024171308067193145926779939198542852303230548485154141172817870836245059251052510134283534335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogK : Rat) * L2.lo))) = N3.frac (4246011404231) 1099511627776 := root129_rdn_cert (4246011404231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246011404304 : Int)-1) * 16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000 < (65210183922729687362845829362090447813574966718705765332926519981780602719095531989037631464821245945773634295433479400047113858818581370515674768164976350275973191672587150393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77136651599614424322070617502860326156336934337159296921494382526111826164358639480445343234871430913167586897553615638742637941953880850076049463957710464345765828748115967 rfl
  have hInt119 : (65210183922729687362845829362090447813574966718705765332926519981780602719095531989037631464821245945773634295433479400047113858818581370515674768164976350275973191672587150393 : Int) * 1099511627776 ≤ (4246011404304 : Int) * 16886284243087784767347505736165513999398796302560568895870002477322844259031517225148444533415988034811630012715002768568546844512553885370005651478020096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16809147591488170343025435118662653673242459368223409598948508094796732432867158585667999190181116603898462425817449152929804206570600004519929602014062385535654234171251884032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) / q11EdgeS002G012082F04LogDown)) + ((q11EdgeS002G012082F04LogK : Rat) * L2.hi))) = N3.frac (4246011404304) 1099511627776 := root129_rup_cert (4246011404304 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082F04LogPositive.lo = N3.frac (4246011404231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082F04LogPositive.hi = N3.frac (265375712769) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246011404231 : Int) * 1099511627776 = (4246011404231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogK : Rat) * L2.lo))) = q11EdgeS002G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246011404304 : Int) * 68719476736 = (265375712769 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082F04LogY * q11EdgeS002G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F04LogY) * q11EdgeS002G012082F04LogP6) / ((1 : Rat) - (q11EdgeS002G012082F04LogY ^ 2))))) + ((q11EdgeS002G012082F04LogUp - q11EdgeS002G012082F04LogDown) / q11EdgeS002G012082F04LogDown)) + ((q11EdgeS002G012082F04LogK : Rat) * L2.hi))) = q11EdgeS002G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082F04LogValue : QI := ⟨((4246011404231 : Rat) / 1099511627776), ((265375712769 : Rat) / 68719476736)⟩
theorem q11EdgeS002G012082F04LogValue_exact : logI q11EdgeS002G012082F04LogArgument = q11EdgeS002G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082F04LogArgument q11EdgeS002G012082F04LogK q11EdgeS002G012082F04LogPositive q11EdgeS002G012082F04LogValue q11EdgeS002G012082F04LogK_exact q11EdgeS002G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04LogArgument = N3.frac (75044950814533616785712867478824430118099001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (75044950814533616785712867478824430118099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75044950814533616785712867478824430118099000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F04LogPositive.lo = N3.frac (4246011404231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082F04LogPositive.hi = N3.frac (265375712769) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G012082F04LogValue.lo = N3.frac (4246011404231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082F04LogValue.hi = N3.frac (265375712769) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246011404231 : Int) * 1099511627776 = (4246011404231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082F04LogPositive.lo = q11EdgeS002G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265375712769 : Int) * 68719476736 = (265375712769 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G012082F04LogPositive.hi = q11EdgeS002G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082F04AtanMagnitude : Rat := ((89283093512801122933 : Rat) / 2097176275000000000)
def q11EdgeS002G012082F04AtanReduced : Rat := ((2097176275000000000 : Rat) / 89283093512801122933)
def q11EdgeS002G012082F04AtanRatio : Rat := ((2097176275000000000 : Rat) / 89283093512801122933)
def q11EdgeS002G012082F04AtanDown : Rat := ((12913249357 : Rat) / 549755813888)
def q11EdgeS002G012082F04AtanUp : Rat := ((25826498715 : Rat) / 1099511627776)
def q11EdgeS002G012082F04AtanIndex : Nat := 0
theorem q11EdgeS002G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082F04AtanArgument = q11EdgeS002G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082F04AtanArgument = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2097176275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097176274999999999 rfl
  have hInt5 : (0 : Int) * 2097176275000000000 ≤ (89283093512801122933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89283093512801122933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082F04AtanMagnitude = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hInt8 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89283093512801122933 : Int) * 2097176275000000000 = (89283093512801122933 : Int) * 2097176275000000000 := rfl
  have hBridge11 : q11EdgeS002G012082F04AtanArgument = q11EdgeS002G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082F04AtanMagnitude = q11EdgeS002G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G012082F04AtanMagnitude = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2097176275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097176274999999999 rfl
  have hInt5 : (1 : Int) * 2097176275000000000 < (89283093512801122933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87185917237801122932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2097176275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2097176275000000000 * (89283093512801122933 : Int) = (2097176275000000000 : Int) * 1 * (89283093512801122933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082F04AtanMagnitude) = N3.frac (2097176275000000000) (89283093512801122933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082F04AtanReduced = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hInt14 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097176275000000000 : Int) * 89283093512801122933 = (2097176275000000000 : Int) * 89283093512801122933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082F04AtanMagnitude) = q11EdgeS002G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082F04AtanIndex_exact : atIdx q11EdgeS002G012082F04AtanReduced = q11EdgeS002G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G012082F04AtanReduced = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89283093512801122933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89283093512801122932 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2097176275000000000 : Int) * 8 < (1 : Int) * 89283093512801122933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72505683312801122932 rfl
  have hBridge13 : q11EdgeS002G012082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082F04AtanIndex]
theorem q11EdgeS002G012082F04AtanRatio_exact : (q11EdgeS002G012082F04AtanReduced - (q11EdgeS002G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082F04AtanReduced * ((q11EdgeS002G012082F04AtanIndex : Rat) / 4)) = q11EdgeS002G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G012082F04AtanReduced = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2097176275000000000 : Int) * 1 - (0 : Int) * 89283093512801122933) * (89283093512801122933 : Int) = (2097176275000000000 : Int) * 89283093512801122933 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082F04AtanReduced - ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2097176275000000000) (89283093512801122933) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2097176275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89283093512801122933 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082F04AtanReduced * ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082F04AtanReduced * ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2097176275000000000 : Int) * 1 * (89283093512801122933 : Int) = (2097176275000000000 : Int) * 89283093512801122933 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F04AtanReduced - ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F04AtanReduced * ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2097176275000000000) (89283093512801122933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082F04AtanRatio = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hInt35 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89283093512801122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2097176275000000000 : Int) * 89283093512801122933 = (2097176275000000000 : Int) * 89283093512801122933 := rfl
  have hBridge38 : ((q11EdgeS002G012082F04AtanReduced - ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F04AtanReduced * ((q11EdgeS002G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082F04AtanDown_exact : rdn q11EdgeS002G012082F04AtanRatio = q11EdgeS002G012082F04AtanDown := by
  have hBridge1 : q11EdgeS002G012082F04AtanRatio = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hInt2 : 0 < (89283093512801122933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25826498714 : Int) * 89283093512801122933 ≤ (2097176275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68158270433119591838 rfl
  have hInt4 : (2097176275000000000 : Int) * 1099511627776 < ((25826498714 : Int)+1) * 89283093512801122933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21124823079681531094 rfl
  have hBridge5 : (rdn q11EdgeS002G012082F04AtanRatio) = N3.frac (25826498714) 1099511627776 := root129_rdn_cert (25826498714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25826498714 : Int) * 549755813888 = (12913249357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082F04AtanRatio) = q11EdgeS002G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082F04AtanUp_exact : rup q11EdgeS002G012082F04AtanRatio = q11EdgeS002G012082F04AtanUp := by
  have hBridge1 : q11EdgeS002G012082F04AtanRatio = N3.frac (2097176275000000000) (89283093512801122933) := rfl
  have hInt2 : 0 < (89283093512801122933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25826498715 : Int)-1) * 89283093512801122933 < (2097176275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68158270433119591837 rfl
  have hInt4 : (2097176275000000000 : Int) * 1099511627776 ≤ (25826498715 : Int) * 89283093512801122933 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21124823079681531095 rfl
  have hBridge5 : (rup q11EdgeS002G012082F04AtanRatio) = N3.frac (25826498715) 1099511627776 := root129_rup_cert (25826498715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F04AtanUp = N3.frac (25826498715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25826498715 : Int) * 1099511627776 = (25826498715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082F04AtanRatio) = q11EdgeS002G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082F04AtanH0 : Rat := ((8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G012082F04AtanH1 : Rat := ((9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G012082F04AtanH2 : Rat := ((19124104380764576860853918403958595169733814677591725903665771299434703837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G012082F04AtanH3 : Rat := ((9039162509702441587419430807754292754175755472815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G012082F04AtanH4 : Rat := ((3323045235859625682220943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F04AtanP1 : Rat := ((166752008956060913449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G012082F04AtanP2 : Rat := ((27806232490882219089922381408936269075601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G012082F04AtanP3 : Rat := ((4636745129353903759548606611065329452721755580653142898657849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G012082F04AtanP4 : Rat := ((773186565336993978343774217545294797913172955942402429536294017434342751053511201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G012082F04AtanP5 : Rat := ((128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G012082F04AtanP6 : Rat := ((21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G012082F04AtanH6_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 6 0 = q11EdgeS002G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082F04AtanH5_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 5 1 = q11EdgeS002G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-166752008956060913449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH6)) = q11EdgeS002G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 5 0 q11EdgeS002G012082F04AtanH6 q11EdgeS002G012082F04AtanH5 q11EdgeS002G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1552cec9d8d23a9e : q11EdgeS002G012082F04AtanH4 = N3.frac (3323045235859625682220943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanH4_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 4 2 = q11EdgeS002G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH4 = N3.frac (3323045235859625682220943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1552cec9d8d23a9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-166752008956060913449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-166752008956060913449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH5) = N3.frac (-166752008956060913449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-166752008956060913449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323045235859625682220943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH5)) = N3.frac (3323045235859625682220943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323045235859625682220943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323045235859625682220943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH5)) = q11EdgeS002G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 4 1 q11EdgeS002G012082F04AtanH5 q11EdgeS002G012082F04AtanH4 q11EdgeS002G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ac70d3ee9abfd73 : q11EdgeS002G012082F04AtanH3 = N3.frac (9039162509702441587419430807754292754175755472815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanH3_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 3 3 = q11EdgeS002G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH3 = N3.frac (9039162509702441587419430807754292754175755472815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ac70d3ee9abfd73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH4 = N3.frac (3323045235859625682220943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1552cec9d8d23a9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-166752008956060913449 : Int) * (3323045235859625682220943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-554124468931459852267013525386918563618162407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH4) = N3.frac (-554124468931459852267013525386918563618162407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-554124468931459852267013525386918563618162407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039162509702441587419430807754292754175755472815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH4)) = N3.frac (9039162509702441587419430807754292754175755472815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039162509702441587419430807754292754175755472815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039162509702441587419430807754292754175755472815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH4)) = q11EdgeS002G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 3 2 q11EdgeS002G012082F04AtanH4 q11EdgeS002G012082F04AtanH3 q11EdgeS002G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_767f8cc99c60fc1a : q11EdgeS002G012082F04AtanH2 = N3.frac (19124104380764576860853918403958595169733814677591725903665771299434703837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanH2_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 2 4 = q11EdgeS002G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH2 = N3.frac (19124104380764576860853918403958595169733814677591725903665771299434703837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_767f8cc99c60fc1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH3 = N3.frac (9039162509702441587419430807754292754175755472815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ac70d3ee9abfd73
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-166752008956060913449 : Int) * (9039162509702441587419430807754292754175755472815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1507298507773191583044969254663876892131878652917125448949169787388935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH3) = N3.frac (-1507298507773191583044969254663876892131878652917125448949169787388935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1507298507773191583044969254663876892131878652917125448949169787388935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19124104380764576860853918403958595169733814677591725903665771299434703837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH3)) = N3.frac (19124104380764576860853918403958595169733814677591725903665771299434703837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19124104380764576860853918403958595169733814677591725903665771299434703837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19124104380764576860853918403958595169733814677591725903665771299434703837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH3)) = q11EdgeS002G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 2 3 q11EdgeS002G012082F04AtanH3 q11EdgeS002G012082F04AtanH2 q11EdgeS002G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_755b4767abc344e8 : q11EdgeS002G012082F04AtanH1 = N3.frac (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanH1_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 1 5 = q11EdgeS002G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH1 = N3.frac (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_755b4767abc344e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH2 = N3.frac (19124104380764576860853918403958595169733814677591725903665771299434703837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_767f8cc99c60fc1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-166752008956060913449 : Int) * (19124104380764576860853918403958595169733814677591725903665771299434703837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3188982824977898469985531347138217092851781098538802957463510823992638415837725343733005203813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH2) = N3.frac (-3188982824977898469985531347138217092851781098538802957463510823992638415837725343733005203813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3188982824977898469985531347138217092851781098538802957463510823992638415837725343733005203813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH2)) = N3.frac (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH2)) = q11EdgeS002G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 1 4 q11EdgeS002G012082F04AtanH2 q11EdgeS002G012082F04AtanH1 q11EdgeS002G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3b8803c0ff92aef : q11EdgeS002G012082F04AtanH0 = N3.frac (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanH0_exact : hsum (-q11EdgeS002G012082F04AtanDown ^ 2) 0 6 = q11EdgeS002G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge8 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (-166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F04AtanH0 = N3.frac (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3b8803c0ff92aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F04AtanH1 = N3.frac (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_755b4767abc344e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-166752008956060913449 : Int) * (9633783776896315637335678807035020737462319013127765686452040618217662765008536631205177972967067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1606452798645768758037172961509905923185855053366515618678148053519133124515234953814915452902427830694044304814384083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH1) = N3.frac (-1606452798645768758037172961509905923185855053366515618678148053519133124515234953814915452902427830694044304814384083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1606452798645768758037172961509905923185855053366515618678148053519133124515234953814915452902427830694044304814384083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH1)) = N3.frac (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F04AtanDown ^ 2)) * q11EdgeS002G012082F04AtanH1)) = q11EdgeS002G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F04AtanDown ^ 2) 0 5 q11EdgeS002G012082F04AtanH1 q11EdgeS002G012082F04AtanH0 q11EdgeS002G012082F04AtanH1_exact hBridge33
theorem q11EdgeS002G012082F04AtanP0_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_77af1c2261ef5cc1 : q11EdgeS002G012082F04AtanP1 = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP1_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP1 = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77af1c2261ef5cc1
  have hBridge2 : q11EdgeS002G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP0 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166752008956060913449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (166752008956060913449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP0 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 0 q11EdgeS002G012082F04AtanP0 q11EdgeS002G012082F04AtanP1 q11EdgeS002G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6753f678be321b9f : q11EdgeS002G012082F04AtanP2 = N3.frac (27806232490882219089922381408936269075601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP2_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP2 = N3.frac (27806232490882219089922381408936269075601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6753f678be321b9f
  have hBridge2 : q11EdgeS002G012082F04AtanP1 = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77af1c2261ef5cc1
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166752008956060913449 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (27806232490882219089922381408936269075601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP1 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (27806232490882219089922381408936269075601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27806232490882219089922381408936269075601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (27806232490882219089922381408936269075601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP1 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 1 q11EdgeS002G012082F04AtanP1 q11EdgeS002G012082F04AtanP2 q11EdgeS002G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c96543f7f29da7a : q11EdgeS002G012082F04AtanP3 = N3.frac (4636745129353903759548606611065329452721755580653142898657849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP3_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP3 = N3.frac (4636745129353903759548606611065329452721755580653142898657849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c96543f7f29da7a
  have hBridge2 : q11EdgeS002G012082F04AtanP2 = N3.frac (27806232490882219089922381408936269075601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6753f678be321b9f
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27806232490882219089922381408936269075601 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4636745129353903759548606611065329452721755580653142898657849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP2 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (4636745129353903759548606611065329452721755580653142898657849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4636745129353903759548606611065329452721755580653142898657849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4636745129353903759548606611065329452721755580653142898657849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP2 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 2 q11EdgeS002G012082F04AtanP2 q11EdgeS002G012082F04AtanP3 q11EdgeS002G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c9affe6ef16e9a4 : q11EdgeS002G012082F04AtanP4 = N3.frac (773186565336993978343774217545294797913172955942402429536294017434342751053511201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP4_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP4 = N3.frac (773186565336993978343774217545294797913172955942402429536294017434342751053511201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c9affe6ef16e9a4
  have hBridge2 : q11EdgeS002G012082F04AtanP3 = N3.frac (4636745129353903759548606611065329452721755580653142898657849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c96543f7f29da7a
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4636745129353903759548606611065329452721755580653142898657849 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (773186565336993978343774217545294797913172955942402429536294017434342751053511201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP3 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (773186565336993978343774217545294797913172955942402429536294017434342751053511201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (773186565336993978343774217545294797913172955942402429536294017434342751053511201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (773186565336993978343774217545294797913172955942402429536294017434342751053511201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP3 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 3 q11EdgeS002G012082F04AtanP3 q11EdgeS002G012082F04AtanP4 q11EdgeS002G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1593171998dbb0cc : q11EdgeS002G012082F04AtanP5 = N3.frac (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP5_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP5 = N3.frac (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1593171998dbb0cc
  have hBridge2 : q11EdgeS002G012082F04AtanP4 = N3.frac (773186565336993978343774217545294797913172955942402429536294017434342751053511201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c9affe6ef16e9a4
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (773186565336993978343774217545294797913172955942402429536294017434342751053511201 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP4 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP4 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 4 q11EdgeS002G012082F04AtanP4 q11EdgeS002G012082F04AtanP5 q11EdgeS002G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64ccb9eaba7377e6 : q11EdgeS002G012082F04AtanP6 = N3.frac (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanP6_exact : (q11EdgeS002G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G012082F04AtanP6 = N3.frac (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_64ccb9eaba7377e6
  have hBridge2 : q11EdgeS002G012082F04AtanP5 = N3.frac (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1593171998dbb0cc
  have hBridge3 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12913249357 : Int) * (12913249357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (166752008956060913449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F04AtanDown ^ 2) = (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanDown) := pow_two q11EdgeS002G012082F04AtanDown
  have hBridge10 : (q11EdgeS002G012082F04AtanDown ^ 2) = N3.frac (166752008956060913449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128930413067780396495314248521468041072545587079547132717472235699589777704928770172413133906813042249 : Int) * (166752008956060913449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F04AtanP5 * (q11EdgeS002G012082F04AtanDown ^ 2)) = N3.frac (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F04AtanP5 * (q11EdgeS002G012082F04AtanDown ^ 2)) = q11EdgeS002G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F04AtanDown ^ 2) 5 q11EdgeS002G012082F04AtanP5 q11EdgeS002G012082F04AtanP6 q11EdgeS002G012082F04AtanP5_exact hBridge19
def q11EdgeS002G012082F04AtanSeries : QI := ⟨((443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Rat) / (45045 * 2 ^ 507)), ((443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082F04AtanShifted : QI := ⟨((443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Rat) / (45045 * 2 ^ 507)), ((443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082F04AtanPositive : QI := ⟨((557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G012082F04AtanValue : QI := ⟨((106330442231 : Rat) / 68719476736), ((850643537849 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_512fbbacb47e5121 : q11EdgeS002G012082F04AtanSeries.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87967c2252a304cd : q11EdgeS002G012082F04AtanSeries.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanSeries_exact : atser q11EdgeS002G012082F04AtanRatio = q11EdgeS002G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082F04AtanRatio q11EdgeS002G012082F04AtanDown q11EdgeS002G012082F04AtanUp q11EdgeS002G012082F04AtanH0 q11EdgeS002G012082F04AtanP6 q11EdgeS002G012082F04AtanSeries
    q11EdgeS002G012082F04AtanDown_exact q11EdgeS002G012082F04AtanUp_exact q11EdgeS002G012082F04AtanH0_exact q11EdgeS002G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04AtanDown = N3.frac (12913249357) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082F04AtanUp = N3.frac (25826498715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082F04AtanH0 = N3.frac (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3b8803c0ff92aef
  have hBridge7 : q11EdgeS002G012082F04AtanP6 = N3.frac (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_64ccb9eaba7377e6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12913249357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12913249357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12913249357 : Int) * (8736182441313793941356962759646337891491297125565050937465535397272012126922706190233412769230376464674583778825625132077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (112812502292930039848458295063476018324704728377798842279899072178483550152080838099731537122179748267327002196162633951916360324489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) = N3.frac (112812502292930039848458295063476018324704728377798842279899072178483550152080838099731537122179748267327002196162633951916360324489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12913249357 : Int) * (21499405394587149707568825756211365646413183351331923770246795918271219513816534350377451085051445699162017209045569306801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) = N3.frac (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat)) = N3.frac (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((112812502292930039848458295063476018324704728377798842279899072178483550152080838099731537122179748267327002196162633951916360324489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) - ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat))) = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((112812502292930039848458295063476018324704728377798842279899072178483550152080838099731537122179748267327002196162633951916360324489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (277627182887534842241725877229641456189636929267910069719712453122926049938397214815980032931339533486624334163530632434746948976957 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (443241327091087464922574317657249421545635403129354437880177767505337799582285113991464996496256803056519788370811382428456155053244206891337632737630274213 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) + ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat))) = N3.frac (443241327091087464922574317657249421545635403129354437880177767505337799582285113991464996496256803056519788370811382428456155053244206891337632737630274213) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25826498715 : Int) * 549755813888 - (12913249357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G012082F04AtanUp - q11EdgeS002G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((443241327091087464922574317657249421545635403129354437880177767505337799582285113991464996496256803056519788370811382428456155053244206891337632737630274213 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) + ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F04AtanUp - q11EdgeS002G012082F04AtanDown)) = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082F04AtanSeries.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_512fbbacb47e5121
  have hBridge52 : q11EdgeS002G012082F04AtanSeries.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87967c2252a304cd
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) - ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat))) = q11EdgeS002G012082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanH0) + ((q11EdgeS002G012082F04AtanDown * q11EdgeS002G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F04AtanUp - q11EdgeS002G012082F04AtanDown)) = q11EdgeS002G012082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_76052a40c2c11507 : q11EdgeS002G012082F04AtanShifted.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_222b829d324a13a4 : q11EdgeS002G012082F04AtanShifted.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanShifted_exact : atanS q11EdgeS002G012082F04AtanReduced = q11EdgeS002G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082F04AtanReduced q11EdgeS002G012082F04AtanRatio q11EdgeS002G012082F04AtanIndex q11EdgeS002G012082F04AtanSeries q11EdgeS002G012082F04AtanShifted
    q11EdgeS002G012082F04AtanIndex_exact q11EdgeS002G012082F04AtanRatio_exact q11EdgeS002G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04AtanSeries.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_512fbbacb47e5121
  have hBridge5 : q11EdgeS002G012082F04AtanSeries.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87967c2252a304cd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082F04AtanSeries.lo) = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082F04AtanSeries.hi) = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082F04AtanShifted.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76052a40c2c11507
  have hBridge17 : q11EdgeS002G012082F04AtanShifted.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_222b829d324a13a4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082F04AtanSeries.lo) = q11EdgeS002G012082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082F04AtanSeries.hi) = q11EdgeS002G012082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d8318ca3a9d8b874 : q11EdgeS002G012082F04AtanPositive.lo = N3.frac (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7665b187631dcd45 : q11EdgeS002G012082F04AtanPositive.hi = N3.frac (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F04AtanPositive_exact : atanP q11EdgeS002G012082F04AtanMagnitude = q11EdgeS002G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082F04AtanMagnitude q11EdgeS002G012082F04AtanReduced q11EdgeS002G012082F04AtanShifted q11EdgeS002G012082F04AtanPositive
    q11EdgeS002G012082F04AtanReduced_exact q11EdgeS002G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04AtanMagnitude = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2097176275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097176274999999999 rfl
  have hInt7 : (1 : Int) * 2097176275000000000 < (89283093512801122933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87185917237801122932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082F04AtanShifted.lo = N3.frac (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76052a40c2c11507
  have hBridge24 : q11EdgeS002G012082F04AtanShifted.hi = N3.frac (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_222b829d324a13a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (443241327108252890148280356483248450746811327963637348443696276476340085378955630345851757038043813360779431417795562617953684512268310170692313012486455973 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F04AtanShifted.hi) = N3.frac (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (443241327091087464920650361279838805088900242800153022588783583585511182799127506691323118970183710357845046742597199461393848417490939608564836381219962203 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F04AtanShifted.lo) = N3.frac (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082F04AtanPositive.lo = N3.frac (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8318ca3a9d8b874
  have hBridge46 : q11EdgeS002G012082F04AtanPositive.hi = N3.frac (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7665b187631dcd45
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F04AtanShifted.hi) = q11EdgeS002G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F04AtanShifted.lo) = q11EdgeS002G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082F04AtanValue_exact : atanI q11EdgeS002G012082F04AtanArgument = q11EdgeS002G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082F04AtanArgument q11EdgeS002G012082F04AtanMagnitude q11EdgeS002G012082F04AtanPositive q11EdgeS002G012082F04AtanValue
    q11EdgeS002G012082F04AtanMagnitude_exact q11EdgeS002G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04AtanArgument = N3.frac (89283093512801122933) (2097176275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2097176275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097176274999999999 rfl
  have hInt7 : (0 : Int) * 2097176275000000000 ≤ (89283093512801122933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89283093512801122933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F04AtanPositive.lo = N3.frac (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8318ca3a9d8b874
  have hBridge10 : q11EdgeS002G012082F04AtanPositive.hi = N3.frac (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7665b187631dcd45
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701287075696 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29477967084002932811870311387210273014510944120612826967262105708115346907264144487054884568340560247927566864958046374325065335932855128920792931462225742201263275114496 rfl
  have hInt13 : (557009050089286483387319936507882338983971837499031613266995718034069249572324037265647198791843643122523630253972175564329904771350646437652597715761960459340299554007471 : Int) * 1099511627776 < ((1701287075696 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 330507091345395774548344849485834658166149800420426854288291750922476320229084891950242237767646629104762107662693182626188097069119409348831119972012974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G012082F04AtanPositive.lo) = N3.frac (1701287075696) 1099511627776 := root129_rdn_cert (1701287075696 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701287075698 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29477969103390010303597816134663040127141696752562746733297625971951853276017405117990737514760351485863279987659350250584658823754033049769091266856767210190240871350271 rfl
  have hInt17 : (557009050089613887892515514479537725725612831157009438742580431456993199935156755806737181016453994395311739108510967009532375896651129651787538799227088682554559606806097 : Int) * 1099511627776 ≤ (1701287075698 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 330507089326008697056617344738381891053519047788476934522256230658639813860331631319306384821226837866826394539991878749928503581298231427982821636618432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G012082F04AtanPositive.hi) = N3.frac (1701287075698) 1099511627776 := root129_rup_cert (1701287075698 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082F04AtanValue.lo = N3.frac (106330442231) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G012082F04AtanValue.hi = N3.frac (850643537849) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701287075696 : Int) * 68719476736 = (106330442231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082F04AtanPositive.lo) = q11EdgeS002G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701287075698 : Int) * 549755813888 = (850643537849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082F04AtanPositive.hi) = q11EdgeS002G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082F04 : EV := ⟨⟨((7330988472729 : Rat) / 1099511627776), ((3665494236491 : Rat) / 549755813888)⟩, ⟨((4246011404231 : Rat) / 2199023255552), ((265375712769 : Rat) / 137438953472)⟩, ⟨((106330442231 : Rat) / 68719476736), ((850643537849 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G012082F04AtU_exact : edge q11EdgeS002G012082F04U q11EdgeS002G012082Y = q11EdgeS002G012082F04 := by
  refine q11Edge082_exact q11EdgeS002G012082F04U q11EdgeS002G012082Y q11EdgeS002G012082F04LogArgument q11EdgeS002G012082F04AtanArgument q11EdgeS002G012082F04LogValue q11EdgeS002G012082F04AtanValue q11EdgeS002G012082F04
    q11EdgeS002G012082F04LogArgument_exact q11EdgeS002G012082F04AtanArgument_exact q11EdgeS002G012082F04LogValue_exact q11EdgeS002G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F04U = N3.frac (8660460070741708924501) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (8660460070741708924501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8660460070741708924501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082F04LogValue.lo = N3.frac (4246011404231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082F04LogValue.hi = N3.frac (265375712769) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246011404231 : Int) * (2199023255552 : Int) = (4246011404231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) = N3.frac (4246011404231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (265375712769 : Int) * (137438953472 : Int) = (265375712769 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) = N3.frac (265375712769) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082F04AtanValue.lo = N3.frac (106330442231) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G012082F04AtanValue.hi = N3.frac (850643537849) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246011404231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046988148679 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046988148679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8660460070741708924501 : Int) * (2046988148679 : Int) * (2762661393721603977761773322240000 : Int) = (17727859126915972125752994173884179 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (17727859126915972125752994173884179) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (20753165517740414496407552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (106330442231 : Int) * (20753165517740414496407552 : Int) = (5199612267653796428828125 : Int) * 251262590038241249 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.lo) = N3.frac (5199612267653796428828125) (20753165517740414496407552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (20753165517740414496407552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17727859126915972125752994173884179 : Int) * 20753165517740414496407552 + (5199612267653796428828125 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (18420031511986045506358594173884179 : Int) * 2762661393721603977761773322240000 * 20753165517740414496407552 := rfl
  have hBridge57 : ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.lo)) = N3.frac (18420031511986045506358594173884179) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((265375712769 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (127936759297 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (127936759297) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8660460070741708924501 : Int) * (127936759297 : Int) * (172666337107600248610110832640000 : Int) = (1107991195471761606932321182835797 : Int) * 1256312950191206245000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (1107991195471761606932321182835797) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (850643537849 : Int) * (2158329213845003107626385408 : Int) = (540759675836630535156484375 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.hi) = N3.frac (540759675836630535156484375) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1107991195471761606932321182835797 : Int) * 2158329213845003107626385408 + (540759675836630535156484375 : Int) * 172666337107600248610110832640000) * (172666337107600248610110832640000 : Int) = (1151251969538692049744839932835797 : Int) * 172666337107600248610110832640000 * 2158329213845003107626385408 := rfl
  have hBridge77 : ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.hi)) = N3.frac (1151251969538692049744839932835797) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7330988472729 : Int) * 2762661393721603977761773322240000 ≤ (18420031511986045506358594173884179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2479254949594151087469671590395904 rfl
  have hInt80 : (18420031511986045506358594173884179 : Int) * 1099511627776 < ((7330988472729 : Int)+1) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283406444127452890292101731844095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.lo))) = N3.frac (7330988472729) 1099511627776 := root129_rdn_cert (7330988472729 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172666337107600248610110832640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7330988472982 : Int)-1) * 172666337107600248610110832640000 < (1151251969538692049744839932835797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144340581326539396173618292457471 rfl
  have hInt84 : (1151251969538692049744839932835797 : Int) * 1099511627776 ≤ (7330988472982 : Int) * 172666337107600248610110832640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28325755781060852436492540182528 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.hi))) = N3.frac (7330988472982) 1099511627776 := root129_rup_cert (7330988472982 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082F04.g.lo = N3.frac (7330988472729) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7330988472729 : Int) * 1099511627776 = (7330988472729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.lo))) = q11EdgeS002G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082F04.g.hi = N3.frac (3665494236491) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7330988472982 : Int) * 549755813888 = (3665494236491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F04AtanValue.hi))) = q11EdgeS002G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082F04.l.lo = N3.frac (4246011404231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246011404231 : Int) * 2199023255552 = (4246011404231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.lo) = q11EdgeS002G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082F04.l.hi = N3.frac (265375712769) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (265375712769 : Int) * 137438953472 = (265375712769 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F04LogValue.hi) = q11EdgeS002G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082F04.a.lo = N3.frac (106330442231) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106330442231 : Int) * 68719476736 = (106330442231 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G012082F04AtanValue.lo = q11EdgeS002G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082F04.a.hi = N3.frac (850643537849) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850643537849 : Int) * 549755813888 = (850643537849 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G012082F04AtanValue.hi = q11EdgeS002G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082F04_exact : edge (q11EdgeS002G012082X + frequencyEdge 4) q11EdgeS002G012082Y = q11EdgeS002G012082F04 := by
  rw [q11EdgeS002G012082F04U_exact]
  exact q11EdgeS002G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
