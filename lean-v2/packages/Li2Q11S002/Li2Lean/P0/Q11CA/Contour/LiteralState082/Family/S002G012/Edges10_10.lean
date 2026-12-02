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
def q11EdgeS002G012082F01U : Rat := ((4891521220168090189501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082F01LogArgument : Rat := ((23968362024976852694419804734246482090629001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082F01AtanArgument : Rat := ((4891521220168090189501 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082F01U_exact : q11EdgeS002G012082X + frequencyEdge 1 = q11EdgeS002G012082F01U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 2 + (3 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (4891521220168090189501 : Int) * 1256312950191206245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G012082X + frequencyEdge 1) = N3.frac (4891521220168090189501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082F01U = N3.frac (4891521220168090189501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4891521220168090189501 : Int) * 1256312950191206245000 = (4891521220168090189501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X + frequencyEdge 1) = q11EdgeS002G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082F01LogArgument_exact : q11EdgeS002G012082F01U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082F01LogArgument := by
  have hBridge1 : q11EdgeS002G012082F01U = N3.frac (4891521220168090189501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4891521220168090189501 : Int) * (4891521220168090189501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (23926979847354721857664179734246482090629001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082F01U * q11EdgeS002G012082F01U) = N3.frac (23926979847354721857664179734246482090629001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01U ^ 2) = (q11EdgeS002G012082F01U * q11EdgeS002G012082F01U) := pow_two q11EdgeS002G012082F01U
  have hBridge8 : (q11EdgeS002G012082F01U ^ 2) = N3.frac (23926979847354721857664179734246482090629001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23926979847354721857664179734246482090629001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082F01U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082F01LogArgument = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 = (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082F01U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082F01AtanArgument_exact : q11EdgeS002G012082F01U / q11EdgeS002G012082Y = q11EdgeS002G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G012082F01U = N3.frac (4891521220168090189501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4891521220168090189501 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (4891521220168090189501 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082F01U / q11EdgeS002G012082Y) = N3.frac (4891521220168090189501) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082F01AtanArgument = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4891521220168090189501 : Int) * 203426098675000000000 = (4891521220168090189501 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082F01U / q11EdgeS002G012082Y) = q11EdgeS002G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082F01LogK : Int := 4
def q11EdgeS002G012082F01LogDown : Rat := ((1043572260785 : Rat) / 1099511627776)
def q11EdgeS002G012082F01LogUp : Rat := ((521786130393 : Rat) / 549755813888)
def q11EdgeS002G012082F01LogY : Rat := ((-55939366991 : Rat) / 2143083888561)
theorem q11EdgeS002G012082F01LogK_exact : logRed q11EdgeS002G012082F01LogArgument = q11EdgeS002G012082F01LogK := by
  have hBridge1 : q11EdgeS002G012082F01LogArgument = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-713058170307728035618008338450873749628999 : Int) * 23968362024976852694419804734246482090629001 + (10828483600336200827889471950860973098940732 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082F01LogArgument.num = (23968362024976852694419804734246482090629001 : Int) ∧ q11EdgeS002G012082F01LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-713058170307728035618008338450873749628999) (10828483600336200827889471950860973098940732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23968362024976852694419804734246482090629001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23968362024976852694419804734246482090629001 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23968362024976852694419804734246482090629001 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25253155661090116215444885250032000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23968362024976852694419804734246482090629001 : Int) * 1 * (25253155661090116215444885250032000400000000 : Int) = (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082F01LogArgument / pow2z (4 : Int)) = N3.frac (23968362024976852694419804734246482090629001) (25253155661090116215444885250032000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25253155661090116215444885250032000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25253155661090116215444885250032000399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23968362024976852694419804734246482090629001 : Int) * 3 ≤ (4 : Int) * 25253155661090116215444885250032000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29107536569429906778520126797388555328112997 rfl
  have hBridge42 : (q11EdgeS002G012082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25253155661090116215444885250032000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25253155661090116215444885250032000399999999 rfl
  have hInt45 : (2 : Int) * 25253155661090116215444885250032000400000000 ≤ (23968362024976852694419804734246482090629001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21398774752750325652369643702675445471887003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23968362024976852694419804734246482090629001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G012082F01LogDown_exact : rdn (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK) = q11EdgeS002G012082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogArgument = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25253155661090116215444885250032000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23968362024976852694419804734246482090629001 : Int) * 1 * (25253155661090116215444885250032000400000000 : Int) = (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK) = N3.frac (23968362024976852694419804734246482090629001) (25253155661090116215444885250032000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25253155661090116215444885250032000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043572260785 : Int) * 25253155661090116215444885250032000400000000 ≤ (23968362024976852694419804734246482090629001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7429038192683980302625965245100131222731776 rfl
  have hInt18 : (23968362024976852694419804734246482090629001 : Int) * 1099511627776 < ((1043572260785 : Int)+1) * 25253155661090116215444885250032000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17824117468406135912818920004931869177268223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK)) = N3.frac (1043572260785) 1099511627776 := root129_rdn_cert (1043572260785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F01LogDown = N3.frac (1043572260785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043572260785 : Int) * 1099511627776 = (1043572260785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK)) = q11EdgeS002G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F01LogUp_exact : rup (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK) = q11EdgeS002G012082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogArgument = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25253155661090116215444885250032000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23968362024976852694419804734246482090629001 : Int) * 1 * (25253155661090116215444885250032000400000000 : Int) = (23968362024976852694419804734246482090629001 : Int) * 1578322228818132263465305328127000025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK) = N3.frac (23968362024976852694419804734246482090629001) (25253155661090116215444885250032000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25253155661090116215444885250032000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043572260786 : Int)-1) * 25253155661090116215444885250032000400000000 < (23968362024976852694419804734246482090629001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7429038192683980302625965245100131222731775 rfl
  have hInt18 : (23968362024976852694419804734246482090629001 : Int) * 1099511627776 ≤ (1043572260786 : Int) * 25253155661090116215444885250032000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17824117468406135912818920004931869177268224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK)) = N3.frac (1043572260786) 1099511627776 := root129_rup_cert (1043572260786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F01LogUp = N3.frac (521786130393) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043572260786 : Int) * 549755813888 = (521786130393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082F01LogArgument / pow2z q11EdgeS002G012082F01LogK)) = q11EdgeS002G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F01LogY_exact : logCoordinate q11EdgeS002G012082F01LogDown = q11EdgeS002G012082F01LogY := by
  have hBridge1 : q11EdgeS002G012082F01LogDown = N3.frac (1043572260785) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1043572260785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-55939366991 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082F01LogDown - (1 : Rat)) = N3.frac (-55939366991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1043572260785 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2143083888561 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082F01LogDown + (1 : Rat)) = N3.frac (2143083888561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55939366991 : Int) * 1099511627776 * (2143083888561 : Int) = (-55939366991 : Int) * 1099511627776 * (2143083888561 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082F01LogDown - (1 : Rat)) / (q11EdgeS002G012082F01LogDown + (1 : Rat))) = N3.frac (-55939366991) (2143083888561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082F01LogDown = ((q11EdgeS002G012082F01LogDown - (1 : Rat)) / (q11EdgeS002G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082F01LogDown = N3.frac (-55939366991) (2143083888561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt23 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55939366991 : Int) * 2143083888561 = (-55939366991 : Int) * 2143083888561 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082F01LogDown = q11EdgeS002G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082F01LogH0 : Rat := ((37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612 : Rat) / 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685)
def q11EdgeS002G012082F01LogH1 : Rat := ((2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567 : Rat) / 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485)
def q11EdgeS002G012082F01LogH2 : Rat := ((355400368919075296498602979944131533480231024919827008397527476438618982112 : Rat) / 1776137005349790721972435188092933244357536970672555750894637543951183848285)
def q11EdgeS002G012082F01LogH3 : Rat := ((11055039162461302447503528281860756677720166539611 : Rat) / 77344264830336672458803944496382056895817969339417)
def q11EdgeS002G012082F01LogH4 : Rat := ((1872187296389677309507580 : Rat) / 16840298029169034444385977)
def q11EdgeS002G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F01LogP1 : Rat := ((3129212779353780394081 : Rat) / 4592808553409736666650721)
def q11EdgeS002G012082F01LogP2 : Rat := ((9791972618471011101361002889434107659834561 : Rat) / 21093890408273637943310166680831470062495809819841)
def q11EdgeS002G012082F01LogP3 : Rat := ((30641165852801787311222750300987155205285471586033870685843633441 : Rat) / 96880200291806766653041919350523631510411107491230313685162047851882755361)
def q11EdgeS002G012082F01LogP4 : Rat := ((95882727760886029538823777110320632378691563161903590668786383026420496925701890062721 : Rat) / 444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281)
def q11EdgeS002G012082F01LogP5 : Rat := ((300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401 : Rat) / 2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601)
def q11EdgeS002G012082F01LogP6 : Rat := ((938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481 : Rat) / 9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321)
theorem q11EdgeS002G012082F01LogH6_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 6 0 = q11EdgeS002G012082F01LogH6 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082F01LogH5_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 5 1 = q11EdgeS002G012082F01LogH5 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4592808553409736666650721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH6)) = q11EdgeS002G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 5 0 q11EdgeS002G012082F01LogH6 q11EdgeS002G012082F01LogH5 q11EdgeS002G012082F01LogH6_exact hBridge32
theorem q11EdgeS002G012082F01LogH4_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 4 2 = q11EdgeS002G012082F01LogH4 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH4 = N3.frac (1872187296389677309507580) (16840298029169034444385977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50520894087507103333157931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (1 : Int) * (50520894087507103333157931 : Int) = (3129212779353780394081 : Int) * 4592808553409736666650721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH5) = N3.frac (3129212779353780394081) (50520894087507103333157931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50520894087507103333157931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16840298029169034444385977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50520894087507103333157931 + (3129212779353780394081 : Int) * 9) * (16840298029169034444385977 : Int) = (1872187296389677309507580 : Int) * 9 * 50520894087507103333157931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH5)) = N3.frac (1872187296389677309507580) (16840298029169034444385977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16840298029169034444385977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16840298029169034444385977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1872187296389677309507580 : Int) * 16840298029169034444385977 = (1872187296389677309507580 : Int) * 16840298029169034444385977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH5)) = q11EdgeS002G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 4 1 q11EdgeS002G012082F01LogH5 q11EdgeS002G012082F01LogH4 q11EdgeS002G012082F01LogH5_exact hBridge32
theorem q11EdgeS002G012082F01LogH3_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 3 3 = q11EdgeS002G012082F01LogH3 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH3 = N3.frac (11055039162461302447503528281860756677720166539611) (77344264830336672458803944496382056895817969339417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH4 = N3.frac (1872187296389677309507580) (16840298029169034444385977) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16840298029169034444385977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (1872187296389677309507580 : Int) * (77344264830336672458803944496382056895817969339417 : Int) = (5858472413206381960107639520462835460456633980 : Int) * 4592808553409736666650721 * 16840298029169034444385977 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH4) = N3.frac (5858472413206381960107639520462835460456633980) (77344264830336672458803944496382056895817969339417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77344264830336672458803944496382056895817969339417 + (5858472413206381960107639520462835460456633980 : Int) * 7) * (77344264830336672458803944496382056895817969339417 : Int) = (11055039162461302447503528281860756677720166539611 : Int) * 7 * 77344264830336672458803944496382056895817969339417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH4)) = N3.frac (11055039162461302447503528281860756677720166539611) (77344264830336672458803944496382056895817969339417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11055039162461302447503528281860756677720166539611 : Int) * 77344264830336672458803944496382056895817969339417 = (11055039162461302447503528281860756677720166539611 : Int) * 77344264830336672458803944496382056895817969339417 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH4)) = q11EdgeS002G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 3 2 q11EdgeS002G012082F01LogH4 q11EdgeS002G012082F01LogH3 q11EdgeS002G012082F01LogH4_exact hBridge32
theorem q11EdgeS002G012082F01LogH2_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 2 4 = q11EdgeS002G012082F01LogH2 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH2 = N3.frac (355400368919075296498602979944131533480231024919827008397527476438618982112) (1776137005349790721972435188092933244357536970672555750894637543951183848285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH3 = N3.frac (11055039162461302447503528281860756677720166539611) (77344264830336672458803944496382056895817969339417) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77344264830336672458803944496382056895817969339417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355227401069958144394487037618586648871507394134511150178927508790236769657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (11055039162461302447503528281860756677720166539611 : Int) * (355227401069958144394487037618586648871507394134511150178927508790236769657 : Int) = (34593569823430420823188465108976921744726157063171643719993529676442491 : Int) * 4592808553409736666650721 * 77344264830336672458803944496382056895817969339417 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH3) = N3.frac (34593569823430420823188465108976921744726157063171643719993529676442491) (355227401069958144394487037618586648871507394134511150178927508790236769657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355227401069958144394487037618586648871507394134511150178927508790236769657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1776137005349790721972435188092933244357536970672555750894637543951183848285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355227401069958144394487037618586648871507394134511150178927508790236769657 + (34593569823430420823188465108976921744726157063171643719993529676442491 : Int) * 5) * (1776137005349790721972435188092933244357536970672555750894637543951183848285 : Int) = (355400368919075296498602979944131533480231024919827008397527476438618982112 : Int) * 5 * 355227401069958144394487037618586648871507394134511150178927508790236769657 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH3)) = N3.frac (355400368919075296498602979944131533480231024919827008397527476438618982112) (1776137005349790721972435188092933244357536970672555750894637543951183848285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1776137005349790721972435188092933244357536970672555750894637543951183848285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1776137005349790721972435188092933244357536970672555750894637543951183848285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355400368919075296498602979944131533480231024919827008397527476438618982112 : Int) * 1776137005349790721972435188092933244357536970672555750894637543951183848285 = (355400368919075296498602979944131533480231024919827008397527476438618982112 : Int) * 1776137005349790721972435188092933244357536970672555750894637543951183848285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH3)) = q11EdgeS002G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 2 3 q11EdgeS002G012082F01LogH3 q11EdgeS002G012082F01LogH2 q11EdgeS002G012082F01LogH3_exact hBridge32
theorem q11EdgeS002G012082F01LogH1_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 1 5 = q11EdgeS002G012082F01LogH1 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH1 = N3.frac (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567) (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH2 = N3.frac (355400368919075296498602979944131533480231024919827008397527476438618982112) (1776137005349790721972435188092933244357536970672555750894637543951183848285) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1776137005349790721972435188092933244357536970672555750894637543951183848285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (355400368919075296498602979944131533480231024919827008397527476438618982112 : Int) * (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) = (1112123376208618517239365642882044782333801060329325102565942221736572494857322875146990449679072 : Int) * 4592808553409736666650721 * 1776137005349790721972435188092933244357536970672555750894637543951183848285 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH2) = N3.frac (1112123376208618517239365642882044782333801060329325102565942221736572494857322875146990449679072) (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 + (1112123376208618517239365642882044782333801060329325102565942221736572494857322875146990449679072 : Int) * 3) * (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) = (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567 : Int) * 3 * 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH2)) = N3.frac (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567) (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567 : Int) * 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 = (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567 : Int) * 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH2)) = q11EdgeS002G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 1 4 q11EdgeS002G012082F01LogH2 q11EdgeS002G012082F01LogH1 q11EdgeS002G012082F01LogH2_exact hBridge32
theorem q11EdgeS002G012082F01LogH0_exact : hsum (q11EdgeS002G012082F01LogY ^ 2) 0 6 = q11EdgeS002G012082F01LogH0 := by
  have hBridge1 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt2 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge6 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge8 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F01LogH0 = N3.frac (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612) (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F01LogH1 = N3.frac (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567) (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485) := rfl
  have hInt19 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3129212779353780394081 : Int) * (2720264533442233298757926840505657801384414185278084771474206708840943921892756774739081664699633567 : Int) * (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) = (8512286541270285555418390396740719179349811610284966613381389681217683675589795534487599911089361411763230562829555716927 : Int) * 4592808553409736666650721 * 8157457230198074040722062424588327269806241152653266339114922299857622048193698355591804022749863485 := rfl
  have hBridge23 : ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH1) = N3.frac (8512286541270285555418390396740719179349811610284966613381389681217683675589795534487599911089361411763230562829555716927) (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 + (8512286541270285555418390396740719179349811610284966613381389681217683675589795534487599911089361411763230562829555716927 : Int) * 1) * (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) = (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612 : Int) * 1 * 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH1)) = N3.frac (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612) (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612 : Int) * 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 = (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612 : Int) * 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F01LogY ^ 2) * q11EdgeS002G012082F01LogH1)) = q11EdgeS002G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 0 5 q11EdgeS002G012082F01LogH1 q11EdgeS002G012082F01LogH0 q11EdgeS002G012082F01LogH1_exact hBridge32
theorem q11EdgeS002G012082F01LogP0_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F01LogP0 := by
  have hBridge1 : q11EdgeS002G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082F01LogP1_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F01LogP1 := by
  have hBridge1 : q11EdgeS002G012082F01LogP1 = N3.frac (3129212779353780394081) (4592808553409736666650721) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3129212779353780394081 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 1 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP0 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3129212779353780394081 : Int) * 4592808553409736666650721 = (3129212779353780394081 : Int) * 4592808553409736666650721 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP0 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 0 q11EdgeS002G012082F01LogP0 q11EdgeS002G012082F01LogP1 q11EdgeS002G012082F01LogP0_exact hBridge19
theorem q11EdgeS002G012082F01LogP2_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F01LogP2 := by
  have hBridge1 : q11EdgeS002G012082F01LogP2 = N3.frac (9791972618471011101361002889434107659834561) (21093890408273637943310166680831470062495809819841) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP1 = N3.frac (3129212779353780394081) (4592808553409736666650721) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21093890408273637943310166680831470062495809819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3129212779353780394081 : Int) * (3129212779353780394081 : Int) * (21093890408273637943310166680831470062495809819841 : Int) = (9791972618471011101361002889434107659834561 : Int) * 4592808553409736666650721 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP1 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (9791972618471011101361002889434107659834561) (21093890408273637943310166680831470062495809819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21093890408273637943310166680831470062495809819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21093890408273637943310166680831470062495809819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9791972618471011101361002889434107659834561 : Int) * 21093890408273637943310166680831470062495809819841 = (9791972618471011101361002889434107659834561 : Int) * 21093890408273637943310166680831470062495809819841 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP1 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 1 q11EdgeS002G012082F01LogP1 q11EdgeS002G012082F01LogP2 q11EdgeS002G012082F01LogP1_exact hBridge19
theorem q11EdgeS002G012082F01LogP3_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F01LogP3 := by
  have hBridge1 : q11EdgeS002G012082F01LogP3 = N3.frac (30641165852801787311222750300987155205285471586033870685843633441) (96880200291806766653041919350523631510411107491230313685162047851882755361) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP2 = N3.frac (9791972618471011101361002889434107659834561) (21093890408273637943310166680831470062495809819841) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (21093890408273637943310166680831470062495809819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96880200291806766653041919350523631510411107491230313685162047851882755361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9791972618471011101361002889434107659834561 : Int) * (3129212779353780394081 : Int) * (96880200291806766653041919350523631510411107491230313685162047851882755361 : Int) = (30641165852801787311222750300987155205285471586033870685843633441 : Int) * 21093890408273637943310166680831470062495809819841 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP2 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (30641165852801787311222750300987155205285471586033870685843633441) (96880200291806766653041919350523631510411107491230313685162047851882755361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96880200291806766653041919350523631510411107491230313685162047851882755361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96880200291806766653041919350523631510411107491230313685162047851882755361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30641165852801787311222750300987155205285471586033870685843633441 : Int) * 96880200291806766653041919350523631510411107491230313685162047851882755361 = (30641165852801787311222750300987155205285471586033870685843633441 : Int) * 96880200291806766653041919350523631510411107491230313685162047851882755361 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP2 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 2 q11EdgeS002G012082F01LogP2 q11EdgeS002G012082F01LogP3 q11EdgeS002G012082F01LogP2_exact hBridge19
theorem q11EdgeS002G012082F01LogP4_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F01LogP4 := by
  have hBridge1 : q11EdgeS002G012082F01LogP4 = N3.frac (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721) (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP3 = N3.frac (30641165852801787311222750300987155205285471586033870685843633441) (96880200291806766653041919350523631510411107491230313685162047851882755361) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (96880200291806766653041919350523631510411107491230313685162047851882755361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30641165852801787311222750300987155205285471586033870685843633441 : Int) * (3129212779353780394081 : Int) * (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 : Int) = (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721 : Int) * 96880200291806766653041919350523631510411107491230313685162047851882755361 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP3 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721) (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721 : Int) * 444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 = (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721 : Int) * 444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP3 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 3 q11EdgeS002G012082F01LogP3 q11EdgeS002G012082F01LogP4 q11EdgeS002G012082F01LogP3_exact hBridge19
theorem q11EdgeS002G012082F01LogP5_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F01LogP5 := by
  have hBridge1 : q11EdgeS002G012082F01LogP5 = N3.frac (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401) (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP4 = N3.frac (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721) (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95882727760886029538823777110320632378691563161903590668786383026420496925701890062721 : Int) * (3129212779353780394081 : Int) * (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 : Int) = (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401 : Int) * 444952212556258584039385223159363305625794971962905436678995761810415748083292637577734764877265281 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP4 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401) (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401 : Int) * 2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 = (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401 : Int) * 2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP4 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 4 q11EdgeS002G012082F01LogP4 q11EdgeS002G012082F01LogP5 q11EdgeS002G012082F01LogP4_exact hBridge19
theorem q11EdgeS002G012082F01LogP6_exact : (q11EdgeS002G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F01LogP6 := by
  have hBridge1 : q11EdgeS002G012082F01LogP6 = N3.frac (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481) (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321) := rfl
  have hBridge2 : q11EdgeS002G012082F01LogP5 = N3.frac (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401) (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601) := rfl
  have hBridge3 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hInt4 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge8 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge10 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge9.trans hBridge8
  have hInt11 : (2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300037457028664049208266338230635498182064947480912991529319660900395874540530220765910328355574973187154401 : Int) * (3129212779353780394081 : Int) * (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 : Int) = (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481 : Int) * 2043580327686971654847422220153137128204180463984963613321258929542427836616362456083529192125703604637074112370192086917601 * 4592808553409736666650721 := rfl
  have hBridge15 : (q11EdgeS002G012082F01LogP5 * (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481) (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481 : Int) * 9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 = (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481 : Int) * 9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 := rfl
  have hBridge19 : (q11EdgeS002G012082F01LogP5 * (q11EdgeS002G012082F01LogY ^ 2)) = q11EdgeS002G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01LogY ^ 2) 5 q11EdgeS002G012082F01LogP5 q11EdgeS002G012082F01LogP6 q11EdgeS002G012082F01LogP5_exact hBridge19
def q11EdgeS002G012082F01LogPositive : QI := ⟨((2991080986047 : Rat) / 1099511627776), ((2991080986049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082F01LogPositive_exact : logPos q11EdgeS002G012082F01LogArgument q11EdgeS002G012082F01LogK = q11EdgeS002G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082F01LogArgument q11EdgeS002G012082F01LogK q11EdgeS002G012082F01LogDown q11EdgeS002G012082F01LogUp q11EdgeS002G012082F01LogY q11EdgeS002G012082F01LogH0 q11EdgeS002G012082F01LogP6 q11EdgeS002G012082F01LogPositive
    q11EdgeS002G012082F01LogDown_exact q11EdgeS002G012082F01LogUp_exact q11EdgeS002G012082F01LogY_exact q11EdgeS002G012082F01LogH0_exact q11EdgeS002G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01LogDown = N3.frac (1043572260785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F01LogUp = N3.frac (521786130393) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082F01LogY = N3.frac (-55939366991) (2143083888561) := rfl
  have hBridge7 : q11EdgeS002G012082F01LogH0 = N3.frac (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612) (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685) := rfl
  have hBridge8 : q11EdgeS002G012082F01LogP6 = N3.frac (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481) (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1043572260785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043572260784 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2143083888561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143083888560 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55939366991 : Int) * 1 < (0 : Int) * 2143083888561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55939366990 rfl
  have hBridge16 : q11EdgeS002G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082F01LogY) = N3.frac (55939366991) (2143083888561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55939366991) (2143083888561))
  have hInt18 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55939366991 : Int) * (37474151627469083957758159093204254736255991651334617877503128431292394688308901490399189455548988779758121957349684482539612 : Int) * (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) = (-2096280320565373004019624403139316579814073830306639304392396984068671394896530697643507122042892364729830856385119249986841287362747492 : Int) * 2143083888561 * 37465639340927813672202740702807514017076641839724332910889747041611177004633311694864701855637899418346358726786854926822685 := rfl
  have hBridge22 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0) = N3.frac (-2096280320565373004019624403139316579814073830306639304392396984068671394896530697643507122042892364729830856385119249986841287362747492) (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2096280320565373004019624403139316579814073830306639304392396984068671394896530697643507122042892364729830856385119249986841287362747492 : Int) * (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) = (-4192560641130746008039248806278633159628147660613278608784793968137342789793061395287014244085784729459661712770238499973682574725494984 : Int) * 1 * 80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) = N3.frac (-4192560641130746008039248806278633159628147660613278608784793968137342789793061395287014244085784729459661712770238499973682574725494984) (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20114499344996557223927128450967158329983522795969908344482100292202317920388498890751451463865075891198233005877804671989667475839071953538963827581273996868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55939366991 : Int) * (938881044818906281867053728668698491384389965079155487886799802434380741270271260040233183367604947606169332962782871552773500481 : Int) * (20114499344996557223927128450967158329983522795969908344482100292202317920388498890751451463865075891198233005877804671989667475839071953538963827581273996868081 : Int) = (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 2143083888561 * 9385773208580595914551252574628056573591851416217114362433347329088412272534382287260079014094184429000473891486108181158590645990196815449374240321 := rfl
  have hBridge32 : ((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) = N3.frac (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671) (20114499344996557223927128450967158329983522795969908344482100292202317920388498890751451463865075891198233005877804671989667475839071953538963827581273996868081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2143083888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55939366991 : Int) * (-55939366991 : Int) * (4592808553409736666650721 : Int) = (3129212779353780394081 : Int) * 2143083888561 * 2143083888561 := rfl
  have hBridge37 : (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) = N3.frac (3129212779353780394081) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082F01LogY ^ 2) = (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogY) := pow_two q11EdgeS002G012082F01LogY
  have hBridge39 : (q11EdgeS002G012082F01LogY ^ 2) = N3.frac (3129212779353780394081) (4592808553409736666650721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4592808553409736666650721 - (3129212779353780394081 : Int) * 1) * (4592808553409736666650721 : Int) = (4589679340630382886256640 : Int) * 1 * 4592808553409736666650721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2)) = N3.frac (4589679340630382886256640) (4592808553409736666650721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20114499344996557223927128450967158329983522795969908344482100292202317920388498890751451463865075891198233005877804671989667475839071953538963827581273996868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4592808553409736666650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20100794757124298225386517795945053124798600219112870835805579219731915879305018764279332259665821911100009684820512962498460211052075245094659987406565974999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4589679340630382886256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 4592808553409736666650721 * (20100794757124298225386517795945053124798600219112870835805579219731915879305018764279332259665821911100009684820512962498460211052075245094659987406565974999040 : Int) = (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 20114499344996557223927128450967158329983522795969908344482100292202317920388498890751451463865075891198233005877804671989667475839071953538963827581273996868081 * (4589679340630382886256640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))) = N3.frac (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671) (20100794757124298225386517795945053124798600219112870835805579219731915879305018764279332259665821911100009684820512962498460211052075245094659987406565974999040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20100794757124298225386517795945053124798600219112870835805579219731915879305018764279332259665821911100009684820512962498460211052075245094659987406565974999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * (10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 : Int) = (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 1 * 20100794757124298225386517795945053124798600219112870835805579219731915879305018764279332259665821911100009684820512962498460211052075245094659987406565974999040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2)))) = N3.frac (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671) (10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G012082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((521786130393 : Int) * 1099511627776 - (1043572260785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043572260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1043572260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1043572260785 : Int) = (1 : Int) * 1099511627776 * (1043572260785 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) / q11EdgeS002G012082F01LogDown) = N3.frac (1) (1043572260785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4192560641130746008039248806278633159628147660613278608784793968137342789793061395287014244085784729459661712770238499973682574725494984 : Int) * 10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 - (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285) * (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) = (-5772752687681357301471885391632379618640981650798386505489281749956684789669619784587411819821628401214075613593062466948377677602048264403346912071368571257509 : Int) * 80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 * 10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) = N3.frac (-5772752687681357301471885391632379618640981650798386505489281749956684789669619784587411819821628401214075613593062466948377677602048264403346912071368571257509) (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5772752687681357301471885391632379618640981650798386505489281749956684789669619784587411819821628401214075613593062466948377677602048264403346912071368571257509 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720) * (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Int) = (28681664466518886366956283685994652578640775894457886610931985295316434664802980259741009675331630436094280537339289642622243056298235010687830798902593632335986968328491044971 : Int) * 110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogK : Rat) * L2.lo)) = N3.frac (28681664466518886366956283685994652578640775894457886610931985295316434664802980259741009675331630436094280537339289642622243056298235010687830798902593632335986968328491044971) (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4192560641130746008039248806278633159628147660613278608784793968137342789793061395287014244085784729459661712770238499973682574725494984 : Int) * 10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 + (52520411327018317636596407199913262763879441905220553201251349212923119481740323533510597469616650424848833252294784396439410867306374022671 : Int) * 80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285) * (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) = (-5772752687681357300316436342437976630635860692400294724683934028041832619242090101903103191223341283476842469261496157601703346051563007681679872990628342758747 : Int) * 80292008046179560122224310539734317189606123351439892294961307392281727089689621940945802747560381946635514564537410049594540870346806285 * 10050397378562149112693258897972526562399300109556435417902789609865957939652509382139666129832910955550004842410256481249230105526037622547329993703282987499520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) = N3.frac (-5772752687681357300316436342437976630635860692400294724683934028041832619242090101903103191223341283476842469261496157601703346051563007681679872990628342758747) (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043572260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5772752687681357300316436342437976630635860692400294724683934028041832619242090101903103191223341283476842469261496157601703346051563007681679872990628342758747 : Int) * 1043572260785 + (1 : Int) * 110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720) * (22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944 : Int) = (-1154550537515083780911865209880883363920289916347328130621321512690609317269100072333140982716611449305616862948220791955838457163574151651257964178590477182431 : Int) * 110554371164183640239625847877697792186392301205120789596930685708525537336177603203536327428162020511050053266512821293741531160786413848020629930736112862494720 * 1043572260785 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) / q11EdgeS002G012082F01LogDown)) = N3.frac (-1154550537515083780911865209880883363920289916347328130621321512690609317269100072333140982716611449305616862948220791955838457163574151651257964178590477182431) (22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1154550537515083780911865209880883363920289916347328130621321512690609317269100072333140982716611449305616862948220791955838457163574151651257964178590477182431 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944) * (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Int) = (28681664466528989439824132733358381803799279947628332722718660118250024729968675656713266245726459381969461412026923785422897048460007623385625066158525662130435488962469359509 : Int) * 22110874232836728047925169575539558437278460241024157919386137141705107467235520640707265485632404102210010653302564258748306232157282769604125986147222572498944 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) / q11EdgeS002G012082F01LogDown)) + ((q11EdgeS002G012082F01LogK : Rat) * L2.hi)) = N3.frac (28681664466528989439824132733358381803799279947628332722718660118250024729968675656713266245726459381969461412026923785422897048460007623385625066158525662130435488962469359509) (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991080986047 : Int) * 10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 ≤ (28681664466518886366956283685994652578640775894457886610931985295316434664802980259741009675331630436094280537339289642622243056298235010687830798902593632335986968328491044971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9966721513152203507797445920059641900899088525739162636022875599070828042147925998907603367798148940289581297331093309675566548724643992531035496781836506382546733903428714496 rfl
  have hInt115 : (28681664466518886366956283685994652578640775894457886610931985295316434664802980259741009675331630436094280537339289642622243056298235010687830798902593632335986968328491044971 : Int) * 1099511627776 < ((2991080986047 : Int)+1) * 10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576564921420363501139040121743507530939166517778979072058435217553387783522087734339803346465959766284863785000833159530435797389172635736312786102390565617453266096571285503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogK : Rat) * L2.lo))) = N3.frac (2991080986047) 1099511627776 := root129_rdn_cert (2991080986047 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991080986049 : Int)-1) * 10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 < (28681664466528989439824132733358381803799279947628332722718660118250024729968675656713266245726459381969461412026923785422897048460007623385625066158525662130435488962469359509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10531881173047883101605801773986495579591691428877915158049752880282273296434235892389701945836364679939228104100669239612914711539008919594690085207433044883166846264734121983 rfl
  have hInt119 : (28681664466528989439824132733358381803799279947628332722718660118250024729968675656713266245726459381969461412026923785422897048460007623385625066158525662130435488962469359509 : Int) * 1099511627776 ≤ (2991080986049 : Int) * 10543286434572567008936486041803149431838255043518141708081310816624215825670013733247406714264108706574445082331926469206002346113816628267348282884227072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11405261524683907330684267816653852246563614640226550031557936341942529235777840857704768427744026635216978231257229593087634574807708672658197676794027116833153735265878016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) / q11EdgeS002G012082F01LogDown)) + ((q11EdgeS002G012082F01LogK : Rat) * L2.hi))) = N3.frac (2991080986049) 1099511627776 := root129_rup_cert (2991080986049 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082F01LogPositive.lo = N3.frac (2991080986047) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082F01LogPositive.hi = N3.frac (2991080986049) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991080986047 : Int) * 1099511627776 = (2991080986047 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogK : Rat) * L2.lo))) = q11EdgeS002G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991080986049 : Int) * 1099511627776 = (2991080986049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082F01LogY * q11EdgeS002G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F01LogY) * q11EdgeS002G012082F01LogP6) / ((1 : Rat) - (q11EdgeS002G012082F01LogY ^ 2))))) + ((q11EdgeS002G012082F01LogUp - q11EdgeS002G012082F01LogDown) / q11EdgeS002G012082F01LogDown)) + ((q11EdgeS002G012082F01LogK : Rat) * L2.hi))) = q11EdgeS002G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082F01LogValue : QI := ⟨((2991080986047 : Rat) / 1099511627776), ((2991080986049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082F01LogValue_exact : logI q11EdgeS002G012082F01LogArgument = q11EdgeS002G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082F01LogArgument q11EdgeS002G012082F01LogK q11EdgeS002G012082F01LogPositive q11EdgeS002G012082F01LogValue q11EdgeS002G012082F01LogK_exact q11EdgeS002G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01LogArgument = N3.frac (23968362024976852694419804734246482090629001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (23968362024976852694419804734246482090629001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23968362024976852694419804734246482090629000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F01LogPositive.lo = N3.frac (2991080986047) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082F01LogPositive.hi = N3.frac (2991080986049) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082F01LogValue.lo = N3.frac (2991080986047) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082F01LogValue.hi = N3.frac (2991080986049) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2991080986047 : Int) * 1099511627776 = (2991080986047 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082F01LogPositive.lo = q11EdgeS002G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2991080986049 : Int) * 1099511627776 = (2991080986049 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082F01LogPositive.hi = q11EdgeS002G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082F01AtanMagnitude : Rat := ((4891521220168090189501 : Rat) / 203426098675000000000)
def q11EdgeS002G012082F01AtanReduced : Rat := ((203426098675000000000 : Rat) / 4891521220168090189501)
def q11EdgeS002G012082F01AtanRatio : Rat := ((203426098675000000000 : Rat) / 4891521220168090189501)
def q11EdgeS002G012082F01AtanDown : Rat := ((45725930813 : Rat) / 1099511627776)
def q11EdgeS002G012082F01AtanUp : Rat := ((22862965407 : Rat) / 549755813888)
def q11EdgeS002G012082F01AtanIndex : Nat := 0
theorem q11EdgeS002G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082F01AtanArgument = q11EdgeS002G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082F01AtanArgument = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (4891521220168090189501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4891521220168090189501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082F01AtanMagnitude = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4891521220168090189501 : Int) * 203426098675000000000 = (4891521220168090189501 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082F01AtanArgument = q11EdgeS002G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082F01AtanMagnitude = q11EdgeS002G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G012082F01AtanMagnitude = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (4891521220168090189501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4688095121493090189500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (4891521220168090189501 : Int) = (203426098675000000000 : Int) * 1 * (4891521220168090189501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082F01AtanMagnitude) = N3.frac (203426098675000000000) (4891521220168090189501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082F01AtanReduced = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hInt14 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 4891521220168090189501 = (203426098675000000000 : Int) * 4891521220168090189501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082F01AtanMagnitude) = q11EdgeS002G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082F01AtanIndex_exact : atIdx q11EdgeS002G012082F01AtanReduced = q11EdgeS002G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G012082F01AtanReduced = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4891521220168090189501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4891521220168090189500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 4891521220168090189501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264112430768090189500 rfl
  have hBridge13 : q11EdgeS002G012082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082F01AtanIndex]
theorem q11EdgeS002G012082F01AtanRatio_exact : (q11EdgeS002G012082F01AtanReduced - (q11EdgeS002G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082F01AtanReduced * ((q11EdgeS002G012082F01AtanIndex : Rat) / 4)) = q11EdgeS002G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G012082F01AtanReduced = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 4891521220168090189501) * (4891521220168090189501 : Int) = (203426098675000000000 : Int) * 4891521220168090189501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082F01AtanReduced - ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (4891521220168090189501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4891521220168090189501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082F01AtanReduced * ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082F01AtanReduced * ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (4891521220168090189501 : Int) = (203426098675000000000 : Int) * 4891521220168090189501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F01AtanReduced - ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F01AtanReduced * ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (4891521220168090189501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082F01AtanRatio = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hInt35 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4891521220168090189501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 4891521220168090189501 = (203426098675000000000 : Int) * 4891521220168090189501 := rfl
  have hBridge38 : ((q11EdgeS002G012082F01AtanReduced - ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F01AtanReduced * ((q11EdgeS002G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082F01AtanDown_exact : rdn q11EdgeS002G012082F01AtanRatio = q11EdgeS002G012082F01AtanDown := by
  have hBridge1 : q11EdgeS002G012082F01AtanRatio = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hInt2 : 0 < (4891521220168090189501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45725930813 : Int) * 4891521220168090189501 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2543014561333215005687 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((45725930813 : Int)+1) * 4891521220168090189501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348506658834875183813 rfl
  have hBridge5 : (rdn q11EdgeS002G012082F01AtanRatio) = N3.frac (45725930813) 1099511627776 := root129_rdn_cert (45725930813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45725930813 : Int) * 1099511627776 = (45725930813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082F01AtanRatio) = q11EdgeS002G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082F01AtanUp_exact : rup q11EdgeS002G012082F01AtanRatio = q11EdgeS002G012082F01AtanUp := by
  have hBridge1 : q11EdgeS002G012082F01AtanRatio = N3.frac (203426098675000000000) (4891521220168090189501) := rfl
  have hInt2 : 0 < (4891521220168090189501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45725930814 : Int)-1) * 4891521220168090189501 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2543014561333215005686 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (45725930814 : Int) * 4891521220168090189501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2348506658834875183814 rfl
  have hBridge5 : (rup q11EdgeS002G012082F01AtanRatio) = N3.frac (45725930814) 1099511627776 := root129_rup_cert (45725930814 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F01AtanUp = N3.frac (22862965407) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45725930814 : Int) * 549755813888 = (22862965407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082F01AtanRatio) = q11EdgeS002G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082F01AtanH0 : Rat := ((8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G012082F01AtanH1 : Rat := ((2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G012082F01AtanH2 : Rat := ((1222914428538194820986422381044146074519734579961949178160779834584810598013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G012082F01AtanH3 : Rat := ((144494304955861401007077929183240027249088928279279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G012082F01AtanH4 : Rat := ((13279366269022483556199215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F01AtanP1 : Rat := ((2090860748715262840969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082F01AtanP2 : Rat := ((4371698670518149501881697701295044984858961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082F01AtanP3 : Rat := ((9140613155397097226015405759232213634908986497315704034637573209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082F01AtanP4 : Rat := ((19111749265810155876743239582487462325491319944387152765827424988987746525741061999521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082F01AtanP5 : Rat := ((39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082F01AtanP6 : Rat := ((83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082F01AtanH6_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 6 0 = q11EdgeS002G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082F01AtanH5_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 5 1 = q11EdgeS002G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2090860748715262840969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH6)) = q11EdgeS002G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 5 0 q11EdgeS002G012082F01AtanH6 q11EdgeS002G012082F01AtanH5 q11EdgeS002G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0cc0e1a5767b6abe : q11EdgeS002G012082F01AtanH4 = N3.frac (13279366269022483556199215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanH4_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 4 2 = q11EdgeS002G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH4 = N3.frac (13279366269022483556199215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc0e1a5767b6abe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2090860748715262840969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2090860748715262840969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH5) = N3.frac (-2090860748715262840969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2090860748715262840969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279366269022483556199215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH5)) = N3.frac (13279366269022483556199215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279366269022483556199215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279366269022483556199215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH5)) = q11EdgeS002G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 4 1 q11EdgeS002G012082F01AtanH5 q11EdgeS002G012082F01AtanH4 q11EdgeS002G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_190c27ecc1ea9c59 : q11EdgeS002G012082F01AtanH3 = N3.frac (144494304955861401007077929183240027249088928279279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanH3_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 3 3 = q11EdgeS002G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH3 = N3.frac (144494304955861401007077929183240027249088928279279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_190c27ecc1ea9c59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH4 = N3.frac (13279366269022483556199215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc0e1a5767b6abe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2090860748715262840969 : Int) * (13279366269022483556199215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27765305699712556440981322238855956692627639335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH4) = N3.frac (-27765305699712556440981322238855956692627639335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27765305699712556440981322238855956692627639335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144494304955861401007077929183240027249088928279279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH4)) = N3.frac (144494304955861401007077929183240027249088928279279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144494304955861401007077929183240027249088928279279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144494304955861401007077929183240027249088928279279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH4)) = q11EdgeS002G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 3 2 q11EdgeS002G012082F01AtanH4 q11EdgeS002G012082F01AtanH3 q11EdgeS002G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8068110ce7b23104 : q11EdgeS002G012082F01AtanH2 = N3.frac (1222914428538194820986422381044146074519734579961949178160779834584810598013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanH2_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 2 4 = q11EdgeS002G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH2 = N3.frac (1222914428538194820986422381044146074519734579961949178160779834584810598013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8068110ce7b23104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH3 = N3.frac (144494304955861401007077929183240027249088928279279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_190c27ecc1ea9c59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2090860748715262840969 : Int) * (144494304955861401007077929183240027249088928279279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-302117470645103882960557394139291389742352114570951963498652582194981351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH3) = N3.frac (-302117470645103882960557394139291389742352114570951963498652582194981351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-302117470645103882960557394139291389742352114570951963498652582194981351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222914428538194820986422381044146074519734579961949178160779834584810598013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH3)) = N3.frac (1222914428538194820986422381044146074519734579961949178160779834584810598013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222914428538194820986422381044146074519734579961949178160779834584810598013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222914428538194820986422381044146074519734579961949178160779834584810598013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH3)) = q11EdgeS002G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 2 3 q11EdgeS002G012082F01AtanH3 q11EdgeS002G012082F01AtanH2 q11EdgeS002G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2507d7474dc6b3d5 : q11EdgeS002G012082F01AtanH1 = N3.frac (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanH1_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 1 5 = q11EdgeS002G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH1 = N3.frac (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2507d7474dc6b3d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH2 = N3.frac (1222914428538194820986422381044146074519734579961949178160779834584810598013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8068110ce7b23104
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2090860748715262840969 : Int) * (1222914428538194820986422381044146074519734579961949178160779834584810598013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2556943777668067818395607554859455137632637358488321408106647058293387471137446002633558206394597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH2) = N3.frac (-2556943777668067818395607554859455137632637358488321408106647058293387471137446002633558206394597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2556943777668067818395607554859455137632637358488321408106647058293387471137446002633558206394597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH2)) = N3.frac (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH2)) = q11EdgeS002G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 1 4 q11EdgeS002G012082F01AtanH2 q11EdgeS002G012082F01AtanH1 q11EdgeS002G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3c9d24506b667b9f : q11EdgeS002G012082F01AtanH0 = N3.frac (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanH0_exact : hsum (-q11EdgeS002G012082F01AtanDown ^ 2) 0 6 = q11EdgeS002G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge8 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (-2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F01AtanH0 = N3.frac (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c9d24506b667b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F01AtanH1 = N3.frac (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2507d7474dc6b3d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2090860748715262840969 : Int) * (2464508082710983077347854463070973237228491085963445627880726409976370395805502389273887652205350683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5152943215031902997749797826094422132992434732848679556103331394628678834778075701615858553472401613823419411705504531827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH1) = N3.frac (-5152943215031902997749797826094422132992434732848679556103331394628678834778075701615858553472401613823419411705504531827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5152943215031902997749797826094422132992434732848679556103331394628678834778075701615858553472401613823419411705504531827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH1)) = N3.frac (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F01AtanDown ^ 2)) * q11EdgeS002G012082F01AtanH1)) = q11EdgeS002G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F01AtanDown ^ 2) 0 5 q11EdgeS002G012082F01AtanH1 q11EdgeS002G012082F01AtanH0 q11EdgeS002G012082F01AtanH1_exact hBridge33
theorem q11EdgeS002G012082F01AtanP0_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d11f705197d0afa : q11EdgeS002G012082F01AtanP1 = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP1_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP1 = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d11f705197d0afa
  have hBridge2 : q11EdgeS002G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP0 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2090860748715262840969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2090860748715262840969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP0 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 0 q11EdgeS002G012082F01AtanP0 q11EdgeS002G012082F01AtanP1 q11EdgeS002G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1883dc4d9ca4cdf6 : q11EdgeS002G012082F01AtanP2 = N3.frac (4371698670518149501881697701295044984858961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP2_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP2 = N3.frac (4371698670518149501881697701295044984858961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1883dc4d9ca4cdf6
  have hBridge2 : q11EdgeS002G012082F01AtanP1 = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d11f705197d0afa
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2090860748715262840969 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4371698670518149501881697701295044984858961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP1 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (4371698670518149501881697701295044984858961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4371698670518149501881697701295044984858961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4371698670518149501881697701295044984858961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP1 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 1 q11EdgeS002G012082F01AtanP1 q11EdgeS002G012082F01AtanP2 q11EdgeS002G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1fa240f3746985cf : q11EdgeS002G012082F01AtanP3 = N3.frac (9140613155397097226015405759232213634908986497315704034637573209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP3_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP3 = N3.frac (9140613155397097226015405759232213634908986497315704034637573209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fa240f3746985cf
  have hBridge2 : q11EdgeS002G012082F01AtanP2 = N3.frac (4371698670518149501881697701295044984858961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1883dc4d9ca4cdf6
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4371698670518149501881697701295044984858961 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9140613155397097226015405759232213634908986497315704034637573209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP2 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (9140613155397097226015405759232213634908986497315704034637573209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9140613155397097226015405759232213634908986497315704034637573209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9140613155397097226015405759232213634908986497315704034637573209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP2 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 2 q11EdgeS002G012082F01AtanP2 q11EdgeS002G012082F01AtanP3 q11EdgeS002G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd32cefef1db5e0b : q11EdgeS002G012082F01AtanP4 = N3.frac (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP4_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP4 = N3.frac (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd32cefef1db5e0b
  have hBridge2 : q11EdgeS002G012082F01AtanP3 = N3.frac (9140613155397097226015405759232213634908986497315704034637573209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fa240f3746985cf
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9140613155397097226015405759232213634908986497315704034637573209 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP3 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP3 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 3 q11EdgeS002G012082F01AtanP3 q11EdgeS002G012082F01AtanP4 q11EdgeS002G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d350a9680011922 : q11EdgeS002G012082F01AtanP5 = N3.frac (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP5_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP5 = N3.frac (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d350a9680011922
  have hBridge2 : q11EdgeS002G012082F01AtanP4 = N3.frac (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd32cefef1db5e0b
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19111749265810155876743239582487462325491319944387152765827424988987746525741061999521 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP4 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP4 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 4 q11EdgeS002G012082F01AtanP4 q11EdgeS002G012082F01AtanP5 q11EdgeS002G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b29cc36b811b9c8b : q11EdgeS002G012082F01AtanP6 = N3.frac (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanP6_exact : (q11EdgeS002G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G012082F01AtanP6 = N3.frac (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b29cc36b811b9c8b
  have hBridge2 : q11EdgeS002G012082F01AtanP5 = N3.frac (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d350a9680011922
  have hBridge3 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45725930813 : Int) * (45725930813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2090860748715262840969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F01AtanDown ^ 2) = (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanDown) := pow_two q11EdgeS002G012082F01AtanDown
  have hBridge10 : (q11EdgeS002G012082F01AtanDown ^ 2) = N3.frac (2090860748715262840969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39960006379170197418194537749195043717633196409182917525720284624299541441242477266163665195544558177175849 : Int) * (2090860748715262840969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F01AtanP5 * (q11EdgeS002G012082F01AtanDown ^ 2)) = N3.frac (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F01AtanP5 * (q11EdgeS002G012082F01AtanDown ^ 2)) = q11EdgeS002G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F01AtanDown ^ 2) 5 q11EdgeS002G012082F01AtanP5 q11EdgeS002G012082F01AtanP6 q11EdgeS002G012082F01AtanP5_exact hBridge19
def q11EdgeS002G012082F01AtanSeries : QI := ⟨((6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Rat) / (45045 * 2 ^ 520)), ((6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G012082F01AtanShifted : QI := ⟨((6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Rat) / (45045 * 2 ^ 520)), ((6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G012082F01AtanPositive : QI := ⟨((4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G012082F01AtanValue : QI := ⟨((1681409229339 : Rat) / 1099511627776), ((1681409229341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e74029a02caa7f5e : q11EdgeS002G012082F01AtanSeries.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_345581630c350a4b : q11EdgeS002G012082F01AtanSeries.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanSeries_exact : atser q11EdgeS002G012082F01AtanRatio = q11EdgeS002G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082F01AtanRatio q11EdgeS002G012082F01AtanDown q11EdgeS002G012082F01AtanUp q11EdgeS002G012082F01AtanH0 q11EdgeS002G012082F01AtanP6 q11EdgeS002G012082F01AtanSeries
    q11EdgeS002G012082F01AtanDown_exact q11EdgeS002G012082F01AtanUp_exact q11EdgeS002G012082F01AtanH0_exact q11EdgeS002G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01AtanDown = N3.frac (45725930813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F01AtanUp = N3.frac (22862965407) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082F01AtanH0 = N3.frac (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c9d24506b667b9f
  have hBridge7 : q11EdgeS002G012082F01AtanP6 = N3.frac (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b29cc36b811b9c8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45725930813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45725930813 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45725930813 : Int) * (8942342884356106360160010133164341722419438137420410792402131339018715331453576663690105290562205184311581071473864560016013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (408896952036190179478745882958451606358040479238019290187418363681708824558188609245285123788932656130541269108854338809024896610108569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) = N3.frac (408896952036190179478745882958451606358040479238019290187418363681708824558188609245285123788932656130541269108854338809024896610108569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45725930813 : Int) * (83550808856618478281018538437910599546550207596103584510946366537766549102301022889010999175773480721146359770509749808834557681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) = N3.frac (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat)) = N3.frac (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((408896952036190179478745882958451606358040479238019290187418363681708824558188609245285123788932656130541269108854338809024896610108569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) - ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat))) = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((408896952036190179478745882958451606358040479238019290187418363681708824558188609245285123788932656130541269108854338809024896610108569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3820438505147924175015196859782281171144903965370219553728831997459651575797583831722046326307418205215327792913135377500708960684863724653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6426239077417574058205484823340618126044109453044758984869802564006464738585002453640009761746244163313482844001459802276425207714348501636324829416369258610517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) + ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat))) = N3.frac (6426239077417574058205484823340618126044109453044758984869802564006464738585002453640009761746244163313482844001459802276425207714348501636324829416369258610517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22862965407 : Int) * 1099511627776 - (45725930813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082F01AtanUp - q11EdgeS002G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6426239077417574058205484823340618126044109453044758984869802564006464738585002453640009761746244163313482844001459802276425207714348501636324829416369258610517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) + ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F01AtanUp - q11EdgeS002G012082F01AtanDown)) = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082F01AtanSeries.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e74029a02caa7f5e
  have hBridge52 : q11EdgeS002G012082F01AtanSeries.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345581630c350a4b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) - ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat))) = q11EdgeS002G012082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanH0) + ((q11EdgeS002G012082F01AtanDown * q11EdgeS002G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F01AtanUp - q11EdgeS002G012082F01AtanDown)) = q11EdgeS002G012082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6f99992375a3e36 : q11EdgeS002G012082F01AtanShifted.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_442d404815b0ba6a : q11EdgeS002G012082F01AtanShifted.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanShifted_exact : atanS q11EdgeS002G012082F01AtanReduced = q11EdgeS002G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082F01AtanReduced q11EdgeS002G012082F01AtanRatio q11EdgeS002G012082F01AtanIndex q11EdgeS002G012082F01AtanSeries q11EdgeS002G012082F01AtanShifted
    q11EdgeS002G012082F01AtanIndex_exact q11EdgeS002G012082F01AtanRatio_exact q11EdgeS002G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01AtanSeries.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e74029a02caa7f5e
  have hBridge5 : q11EdgeS002G012082F01AtanSeries.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345581630c350a4b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082F01AtanSeries.lo) = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082F01AtanSeries.hi) = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082F01AtanShifted.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f99992375a3e36
  have hBridge17 : q11EdgeS002G012082F01AtanShifted.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_442d404815b0ba6a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082F01AtanSeries.lo) = q11EdgeS002G012082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082F01AtanSeries.hi) = q11EdgeS002G012082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_41ab89de1a118154 : q11EdgeS002G012082F01AtanPositive.lo = N3.frac (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6d6b92a8ac355a8 : q11EdgeS002G012082F01AtanPositive.hi = N3.frac (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F01AtanPositive_exact : atanP q11EdgeS002G012082F01AtanMagnitude = q11EdgeS002G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082F01AtanMagnitude q11EdgeS002G012082F01AtanReduced q11EdgeS002G012082F01AtanShifted q11EdgeS002G012082F01AtanPositive
    q11EdgeS002G012082F01AtanReduced_exact q11EdgeS002G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01AtanMagnitude = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (4891521220168090189501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4688095121493090189500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082F01AtanShifted.lo = N3.frac (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f99992375a3e36
  have hBridge24 : q11EdgeS002G012082F01AtanShifted.hi = N3.frac (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_442d404815b0ba6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6426239077558193221654468693403202173260142629287204588206146189496915463831327323615146104104563351725977839842354206388788969042673955700798370227991099588437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F01AtanShifted.hi) = N3.frac (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6426239077417574031729845982665503593188795214753550468835618083990843231244196711244624341468988209479701802691051640134203602826320335556411731870263646765227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F01AtanShifted.lo) = N3.frac (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082F01AtanPositive.lo = N3.frac (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ab89de1a118154
  have hBridge46 : q11EdgeS002G012082F01AtanPositive.hi = N3.frac (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d6b92a8ac355a8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F01AtanShifted.hi) = q11EdgeS002G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F01AtanShifted.lo) = q11EdgeS002G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082F01AtanValue_exact : atanI q11EdgeS002G012082F01AtanArgument = q11EdgeS002G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082F01AtanArgument q11EdgeS002G012082F01AtanMagnitude q11EdgeS002G012082F01AtanPositive q11EdgeS002G012082F01AtanValue
    q11EdgeS002G012082F01AtanMagnitude_exact q11EdgeS002G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01AtanArgument = N3.frac (4891521220168090189501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (4891521220168090189501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4891521220168090189501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F01AtanPositive.lo = N3.frac (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ab89de1a118154
  have hBridge10 : q11EdgeS002G012082F01AtanPositive.hi = N3.frac (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d6b92a8ac355a8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681409229339 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270550689806660088558980484414068591683669106564926119493312601843509621462745250945725061486362515696979755153405181064170411593299173302348481427856308160112748749737951232 rfl
  have hInt13 : (4509703812505030576072290169256642882356113944887688324650406765370058948265694615883675952874164723262767001249940755021175692162635163517669564778032118551512745512591311807 : Int) * 1099511627776 < ((1681409229339 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2678446908846974122135902113457915484548303712715270949352184591674297315718226055548612964690044539480254058577113686908033414828888977299395189077412530239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G012082F01AtanPositive.lo) = N3.frac (1681409229339) 1099511627776 := root129_rdn_cert (1681409229339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681409229341 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270551261253335298569820897576004812589718551368987161343306134513246845686436405706377531912273315603011828507703405964506754767511604310032500712903534265878453218101428223 rfl
  have hInt17 : (4509703812507712674283534461272465423909606428375202963800077984017891059872341432684137793396471998737619139477122964366553922201906074892144892045323102578889940732793437249 : Int) * 1099511627776 ≤ (1681409229341 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2678446337400298912125061700295979263642254267911209907502191059004560091494534900787960494264133739574221985222815462007697071654676546291711169792365304134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G012082F01AtanPositive.hi) = N3.frac (1681409229341) 1099511627776 := root129_rup_cert (1681409229341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082F01AtanValue.lo = N3.frac (1681409229339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082F01AtanValue.hi = N3.frac (1681409229341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681409229339 : Int) * 1099511627776 = (1681409229339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082F01AtanPositive.lo) = q11EdgeS002G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681409229341 : Int) * 1099511627776 = (1681409229341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082F01AtanPositive.hi) = q11EdgeS002G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082F01 : EV := ⟨⟨((907109218929 : Rat) / 549755813888), ((226777304733 : Rat) / 137438953472)⟩, ⟨((2991080986047 : Rat) / 2199023255552), ((2991080986049 : Rat) / 2199023255552)⟩, ⟨((1681409229339 : Rat) / 1099511627776), ((1681409229341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082F01AtU_exact : edge q11EdgeS002G012082F01U q11EdgeS002G012082Y = q11EdgeS002G012082F01 := by
  refine q11Edge082_exact q11EdgeS002G012082F01U q11EdgeS002G012082Y q11EdgeS002G012082F01LogArgument q11EdgeS002G012082F01AtanArgument q11EdgeS002G012082F01LogValue q11EdgeS002G012082F01AtanValue q11EdgeS002G012082F01
    q11EdgeS002G012082F01LogArgument_exact q11EdgeS002G012082F01AtanArgument_exact q11EdgeS002G012082F01LogValue_exact q11EdgeS002G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F01U = N3.frac (4891521220168090189501) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (4891521220168090189501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4891521220168090189501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082F01LogValue.lo = N3.frac (2991080986047) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082F01LogValue.hi = N3.frac (2991080986049) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2991080986047 : Int) * (2199023255552 : Int) = (2991080986047 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) = N3.frac (2991080986047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2991080986049 : Int) * (2199023255552 : Int) = (2991080986049 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) = N3.frac (2991080986049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082F01AtanValue.lo = N3.frac (1681409229339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082F01AtanValue.hi = N3.frac (1681409229341) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2991080986047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792057730495 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (792057730495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4891521220168090189501 : Int) * (792057730495 : Int) * (552532278744320795552354664448000 : Int) = (774873439262894147582927307306599 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (774873439262894147582927307306599) (552532278744320795552354664448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1681409229339 : Int) * (4316658427690006215252770816 : Int) = (1068882874376784746955703125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.lo) = N3.frac (1068882874376784746955703125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552532278744320795552354664448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((774873439262894147582927307306599 : Int) * 4316658427690006215252770816 + (1068882874376784746955703125 : Int) * 552532278744320795552354664448000) * (552532278744320795552354664448000 : Int) = (911690447183122595193257307306599 : Int) * 552532278744320795552354664448000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.lo)) = N3.frac (911690447183122595193257307306599) (552532278744320795552354664448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2991080986049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792057730497 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (792057730497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4891521220168090189501 : Int) * (792057730497 : Int) * (2762661393721603977761773322240000 : Int) = (3874367196324253780354972716911997 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (3874367196324253780354972716911997) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1681409229341 : Int) * (4316658427690006215252770816 : Int) = (1068882874378056160072421875 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.hi) = N3.frac (1068882874378056160072421875) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3874367196324253780354972716911997 : Int) * 4316658427690006215252770816 + (1068882874378056160072421875 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (4558452235926209722801322716911997 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.hi)) = N3.frac (4558452235926209722801322716911997) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552532278744320795552354664448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1814218437858 : Int) * 552532278744320795552354664448000 ≤ (911690447183122595193257307306599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501787099287181667854994924109824 rfl
  have hInt80 : (911690447183122595193257307306599 : Int) * 1099511627776 < ((1814218437858 : Int)+1) * 552532278744320795552354664448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50745179457139127697359740338175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.lo))) = N3.frac (1814218437858) 1099511627776 := root129_rdn_cert (1814218437858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1814218437864 : Int)-1) * 2762661393721603977761773322240000 < (4558452235926209722801322716911997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346874889548695286836149639708671 rfl
  have hInt84 : (4558452235926209722801322716911997 : Int) * 1099511627776 ≤ (1814218437864 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2415786504172908690925623682531328 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.hi))) = N3.frac (1814218437864) 1099511627776 := root129_rup_cert (1814218437864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082F01.g.lo = N3.frac (907109218929) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1814218437858 : Int) * 549755813888 = (907109218929 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.lo))) = q11EdgeS002G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082F01.g.hi = N3.frac (226777304733) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1814218437864 : Int) * 137438953472 = (226777304733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F01AtanValue.hi))) = q11EdgeS002G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082F01.l.lo = N3.frac (2991080986047) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2991080986047 : Int) * 2199023255552 = (2991080986047 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.lo) = q11EdgeS002G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082F01.l.hi = N3.frac (2991080986049) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2991080986049 : Int) * 2199023255552 = (2991080986049 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F01LogValue.hi) = q11EdgeS002G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082F01.a.lo = N3.frac (1681409229339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681409229339 : Int) * 1099511627776 = (1681409229339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082F01AtanValue.lo = q11EdgeS002G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082F01.a.hi = N3.frac (1681409229341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681409229341 : Int) * 1099511627776 = (1681409229341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082F01AtanValue.hi = q11EdgeS002G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082F01_exact : edge (q11EdgeS002G012082X + frequencyEdge 1) q11EdgeS002G012082Y = q11EdgeS002G012082F01 := by
  rw [q11EdgeS002G012082F01U_exact]
  exact q11EdgeS002G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
