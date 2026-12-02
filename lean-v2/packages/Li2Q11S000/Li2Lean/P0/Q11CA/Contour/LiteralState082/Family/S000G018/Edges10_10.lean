/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G018.Coordinates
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
def q11EdgeS000G018082F01U : Rat := ((31253374407987169429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082F01LogArgument : Rat := ((976840994122754395429337310687552186041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082F01AtanArgument : Rat := ((31253374407987169429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082F01U_exact : q11EdgeS000G018082X + frequencyEdge 1 = q11EdgeS000G018082F01U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 2 + (3 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (31253374407987169429 : Int) * 8001610911236605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G018082X + frequencyEdge 1) = N3.frac (31253374407987169429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082F01U = N3.frac (31253374407987169429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31253374407987169429 : Int) * 8001610911236605000 = (31253374407987169429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X + frequencyEdge 1) = q11EdgeS000G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082F01LogArgument_exact : q11EdgeS000G018082F01U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082F01LogArgument := by
  have hBridge1 : q11EdgeS000G018082F01U = N3.frac (31253374407987169429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31253374407987169429 : Int) * (31253374407987169429 : Int) * (64025777174820692220250291926025000000 : Int) = (976773411885827353185337310687552186041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082F01U * q11EdgeS000G018082F01U) = N3.frac (976773411885827353185337310687552186041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01U ^ 2) = (q11EdgeS000G018082F01U * q11EdgeS000G018082F01U) := pow_two q11EdgeS000G018082F01U
  have hBridge8 : (q11EdgeS000G018082F01U ^ 2) = N3.frac (976773411885827353185337310687552186041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((976773411885827353185337310687552186041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082F01U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082F01LogArgument = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 = (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082F01U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082F01AtanArgument_exact : q11EdgeS000G018082F01U / q11EdgeS000G018082Y = q11EdgeS000G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G018082F01U = N3.frac (31253374407987169429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31253374407987169429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (31253374407987169429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082F01U / q11EdgeS000G018082Y) = N3.frac (31253374407987169429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082F01AtanArgument = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31253374407987169429 : Int) * 259965838000000000 = (31253374407987169429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082F01U / q11EdgeS000G018082Y) = q11EdgeS000G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082F01LogK : Int := 4
def q11EdgeS000G018082F01LogDown : Rat := ((1048452747197 : Rat) / 1099511627776)
def q11EdgeS000G018082F01LogUp : Rat := ((524226373599 : Rat) / 549755813888)
def q11EdgeS000G018082F01LogY : Rat := ((-51058880579 : Rat) / 2147964374973)
theorem q11EdgeS000G018082F01LogK_exact : logRed q11EdgeS000G018082F01LogArgument = q11EdgeS000G018082F01LogK := by
  have hBridge1 : q11EdgeS000G018082F01LogArgument = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-24381138751347497637232207527147008439 : Int) * 976840994122754395429337310687552186041 + (371982924169444879696685044456557685837 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082F01LogArgument.num = (976840994122754395429337310687552186041 : Int) ∧ q11EdgeS000G018082F01LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (-24381138751347497637232207527147008439) (371982924169444879696685044456557685837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 976840994122754395429337310687552186041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (976840994122754395429337310687552186041 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 976840994122754395429337310687552186041 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1024412434797131075524004670816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976840994122754395429337310687552186041 : Int) * 1 * (1024412434797131075524004670816400000000 : Int) = (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082F01LogArgument / pow2z (4 : Int)) = N3.frac (976840994122754395429337310687552186041) (1024412434797131075524004670816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1024412434797131075524004670816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024412434797131075524004670816399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (976840994122754395429337310687552186041 : Int) * 3 ≤ (4 : Int) * 1024412434797131075524004670816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1167126756820261115808006751202943441877 rfl
  have hBridge42 : (q11EdgeS000G018082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1024412434797131075524004670816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024412434797131075524004670816399999999 rfl
  have hInt45 : (2 : Int) * 1024412434797131075524004670816400000000 ≤ (976840994122754395429337310687552186041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881698112774001035240002590429856558123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 125 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 976840994122754395429337310687552186041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G018082F01LogDown_exact : rdn (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK) = q11EdgeS000G018082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogArgument = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024412434797131075524004670816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (976840994122754395429337310687552186041 : Int) * 1 * (1024412434797131075524004670816400000000 : Int) = (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK) = N3.frac (976840994122754395429337310687552186041) (1024412434797131075524004670816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1024412434797131075524004670816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048452747197 : Int) * 1024412434797131075524004670816400000000 ≤ (976840994122754395429337310687552186041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416020971927457422526513013256295074816 rfl
  have hInt18 : (976840994122754395429337310687552186041 : Int) * 1099511627776 < ((1048452747197 : Int)+1) * 1024412434797131075524004670816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608391462869673652997491657560104925183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK)) = N3.frac (1048452747197) 1099511627776 := root129_rdn_cert (1048452747197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F01LogDown = N3.frac (1048452747197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048452747197 : Int) * 1099511627776 = (1048452747197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK)) = q11EdgeS000G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F01LogUp_exact : rup (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK) = q11EdgeS000G018082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogArgument = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1024412434797131075524004670816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (976840994122754395429337310687552186041 : Int) * 1 * (1024412434797131075524004670816400000000 : Int) = (976840994122754395429337310687552186041 : Int) * 64025777174820692220250291926025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK) = N3.frac (976840994122754395429337310687552186041) (1024412434797131075524004670816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1024412434797131075524004670816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048452747198 : Int)-1) * 1024412434797131075524004670816400000000 < (976840994122754395429337310687552186041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416020971927457422526513013256295074815 rfl
  have hInt18 : (976840994122754395429337310687552186041 : Int) * 1099511627776 ≤ (1048452747198 : Int) * 1024412434797131075524004670816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608391462869673652997491657560104925184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK)) = N3.frac (1048452747198) 1099511627776 := root129_rup_cert (1048452747198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F01LogUp = N3.frac (524226373599) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048452747198 : Int) * 549755813888 = (524226373599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082F01LogArgument / pow2z q11EdgeS000G018082F01LogK)) = q11EdgeS000G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F01LogY_exact : logCoordinate q11EdgeS000G018082F01LogDown = q11EdgeS000G018082F01LogY := by
  have hBridge1 : q11EdgeS000G018082F01LogDown = N3.frac (1048452747197) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048452747197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51058880579 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082F01LogDown - (1 : Rat)) = N3.frac (-51058880579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048452747197 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147964374973 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082F01LogDown + (1 : Rat)) = N3.frac (2147964374973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51058880579 : Int) * 1099511627776 * (2147964374973 : Int) = (-51058880579 : Int) * 1099511627776 * (2147964374973 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082F01LogDown - (1 : Rat)) / (q11EdgeS000G018082F01LogDown + (1 : Rat))) = N3.frac (-51058880579) (2147964374973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082F01LogDown = ((q11EdgeS000G018082F01LogDown - (1 : Rat)) / (q11EdgeS000G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082F01LogDown = N3.frac (-51058880579) (2147964374973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt23 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51058880579 : Int) * 2147964374973 = (-51058880579 : Int) * 2147964374973 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082F01LogDown = q11EdgeS000G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082F01LogH0 : Rat := ((38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268 : Rat) / 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565)
def q11EdgeS000G018082F01LogH1 : Rat := ((2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783 : Rat) / 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485)
def q11EdgeS000G018082F01LogH2 : Rat := ((360254323603310284837481533783015215079336020394366732037516463165612287968 : Rat) / 1800544583238985185322067262520173130929610058416865426416285341248283958965)
def q11EdgeS000G018082F01LogH3 : Rat := ((78085543773572519602397655996235058267756495376845 : Rat) / 546358579058705513547746174503230100448272836140319)
def q11EdgeS000G018082F01LogH4 : Rat := ((1880545318565128936542044 : Rat) / 16917086839228218678752673)
def q11EdgeS000G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F01LogP1 : Rat := ((2607009285980583375241 : Rat) / 4613750956153150548750729)
def q11EdgeS000G018082F01LogP2 : Rat := ((6796497417188991153901395981169031811808081 : Rat) / 21286697885404110917444656149476497420062578031441)
def q11EdgeS000G018082F01LogP3 : Rat := ((17718531878754750915167723133449673244360441895998954585899122521 : Rat) / 98211522722126464653930941592009443505251457731829023259070109522633670489)
def q11EdgeS000G018082F01LogP4 : Rat := ((46192377141856627667689092173671991840082823167335812038493262866848044511382376902561 : Rat) / 453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481)
def q11EdgeS000G018082F01LogP5 : Rat := ((120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201 : Rat) / 2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649)
def q11EdgeS000G018082F01LogP6 : Rat := ((313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441 : Rat) / 9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121)
theorem q11EdgeS000G018082F01LogH6_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 6 0 = q11EdgeS000G018082F01LogH6 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082F01LogH5_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 5 1 = q11EdgeS000G018082F01LogH5 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4613750956153150548750729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH6)) = q11EdgeS000G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 5 0 q11EdgeS000G018082F01LogH6 q11EdgeS000G018082F01LogH5 q11EdgeS000G018082F01LogH6_exact hBridge32
theorem q11EdgeS000G018082F01LogH4_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 4 2 = q11EdgeS000G018082F01LogH4 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH4 = N3.frac (1880545318565128936542044) (16917086839228218678752673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50751260517684656036258019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (1 : Int) * (50751260517684656036258019 : Int) = (2607009285980583375241 : Int) * 4613750956153150548750729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH5) = N3.frac (2607009285980583375241) (50751260517684656036258019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50751260517684656036258019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16917086839228218678752673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50751260517684656036258019 + (2607009285980583375241 : Int) * 9) * (16917086839228218678752673 : Int) = (1880545318565128936542044 : Int) * 9 * 50751260517684656036258019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH5)) = N3.frac (1880545318565128936542044) (16917086839228218678752673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16917086839228218678752673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16917086839228218678752673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880545318565128936542044 : Int) * 16917086839228218678752673 = (1880545318565128936542044 : Int) * 16917086839228218678752673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH5)) = q11EdgeS000G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 4 1 q11EdgeS000G018082F01LogH5 q11EdgeS000G018082F01LogH4 q11EdgeS000G018082F01LogH5_exact hBridge32
theorem q11EdgeS000G018082F01LogH3_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 3 3 = q11EdgeS000G018082F01LogH3 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH3 = N3.frac (78085543773572519602397655996235058267756495376845) (546358579058705513547746174503230100448272836140319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH4 = N3.frac (1880545318565128936542044) (16917086839228218678752673) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16917086839228218678752673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78051225579815073363963739214747157206896119448617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (1880545318565128936542044 : Int) * (78051225579815073363963739214747157206896119448617 : Int) = (4902599108206605490559540212557294408625132604 : Int) * 4613750956153150548750729 * 16917086839228218678752673 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH4) = N3.frac (4902599108206605490559540212557294408625132604) (78051225579815073363963739214747157206896119448617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78051225579815073363963739214747157206896119448617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (546358579058705513547746174503230100448272836140319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78051225579815073363963739214747157206896119448617 + (4902599108206605490559540212557294408625132604 : Int) * 7) * (546358579058705513547746174503230100448272836140319 : Int) = (78085543773572519602397655996235058267756495376845 : Int) * 7 * 78051225579815073363963739214747157206896119448617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH4)) = N3.frac (78085543773572519602397655996235058267756495376845) (546358579058705513547746174503230100448272836140319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (546358579058705513547746174503230100448272836140319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (546358579058705513547746174503230100448272836140319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78085543773572519602397655996235058267756495376845 : Int) * 546358579058705513547746174503230100448272836140319 = (78085543773572519602397655996235058267756495376845 : Int) * 546358579058705513547746174503230100448272836140319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH4)) = q11EdgeS000G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 3 2 q11EdgeS000G018082F01LogH4 q11EdgeS000G018082F01LogH3 q11EdgeS000G018082F01LogH4_exact hBridge32
theorem q11EdgeS000G018082F01LogH2_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 2 4 = q11EdgeS000G018082F01LogH2 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH2 = N3.frac (360254323603310284837481533783015215079336020394366732037516463165612287968) (1800544583238985185322067262520173130929610058416865426416285341248283958965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH3 = N3.frac (78085543773572519602397655996235058267756495376845) (546358579058705513547746174503230100448272836140319) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546358579058705513547746174503230100448272836140319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (360108916647797037064413452504034626185922011683373085283257068249656791793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (78085543773572519602397655996235058267756495376845 : Int) * (360108916647797037064413452504034626185922011683373085283257068249656791793 : Int) = (29081391102649554613616255796117778682801742198729350851878983191099235 : Int) * 4613750956153150548750729 * 546358579058705513547746174503230100448272836140319 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH3) = N3.frac (29081391102649554613616255796117778682801742198729350851878983191099235) (360108916647797037064413452504034626185922011683373085283257068249656791793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (360108916647797037064413452504034626185922011683373085283257068249656791793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1800544583238985185322067262520173130929610058416865426416285341248283958965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 360108916647797037064413452504034626185922011683373085283257068249656791793 + (29081391102649554613616255796117778682801742198729350851878983191099235 : Int) * 5) * (1800544583238985185322067262520173130929610058416865426416285341248283958965 : Int) = (360254323603310284837481533783015215079336020394366732037516463165612287968 : Int) * 5 * 360108916647797037064413452504034626185922011683373085283257068249656791793 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH3)) = N3.frac (360254323603310284837481533783015215079336020394366732037516463165612287968) (1800544583238985185322067262520173130929610058416865426416285341248283958965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1800544583238985185322067262520173130929610058416865426416285341248283958965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1800544583238985185322067262520173130929610058416865426416285341248283958965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (360254323603310284837481533783015215079336020394366732037516463165612287968 : Int) * 1800544583238985185322067262520173130929610058416865426416285341248283958965 = (360254323603310284837481533783015215079336020394366732037516463165612287968 : Int) * 1800544583238985185322067262520173130929610058416865426416285341248283958965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH3)) = q11EdgeS000G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 2 3 q11EdgeS000G018082F01LogH3 q11EdgeS000G018082F01LogH2 q11EdgeS000G018082F01LogH3_exact hBridge32
theorem q11EdgeS000G018082F01LogH1_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 1 5 = q11EdgeS000G018082F01LogH1 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH1 = N3.frac (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783) (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH2 = N3.frac (360254323603310284837481533783015215079336020394366732037516463165612287968) (1800544583238985185322067262520173130929610058416865426416285341248283958965) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1800544583238985185322067262520173130929610058416865426416285341248283958965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (360254323603310284837481533783015215079336020394366732037516463165612287968 : Int) * (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) = (939186366948483969891406526854908588551059643723616306588409329817222629932710531780045893400288 : Int) * 4613750956153150548750729 * 1800544583238985185322067262520173130929610058416865426416285341248283958965 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH2) = N3.frac (939186366948483969891406526854908588551059643723616306588409329817222629932710531780045893400288) (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 + (939186366948483969891406526854908588551059643723616306588409329817222629932710531780045893400288 : Int) * 3) * (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) = (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783 : Int) * 3 * 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH2)) = N3.frac (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783) (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783 : Int) * 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 = (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783 : Int) * 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH2)) = q11EdgeS000G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 1 4 q11EdgeS000G018082F01LogH2 q11EdgeS000G018082F01LogH1 q11EdgeS000G018082F01LogH2_exact hBridge32
theorem q11EdgeS000G018082F01LogH0_exact : hsum (q11EdgeS000G018082F01LogY ^ 2) 0 6 = q11EdgeS000G018082F01LogH0 := by
  have hBridge1 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt2 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge6 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge8 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F01LogH0 = N3.frac (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268) (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F01LogH1 = N3.frac (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783) (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485) := rfl
  have hInt19 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607009285980583375241 : Int) * (2770027283872029772710800816818564248272376454880150713617919852395216919256214940820140789576678783 : Int) * (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) = (7221486851473955072782391947269980294747138116966475279831849130474394629413169969642441567369219530899418587613012211703 : Int) * 4613750956153150548750729 * 8307264292515243866222728230875128019051476185709281291933994329196199089878846690865082231049835485 := rfl
  have hBridge23 : ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH1) = N3.frac (7221486851473955072782391947269980294747138116966475279831849130474394629413169969642441567369219530899418587613012211703) (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 + (7221486851473955072782391947269980294747138116966475279831849130474394629413169969642441567369219530899418587613012211703 : Int) * 1) * (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) = (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268 : Int) * 1 * 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH1)) = N3.frac (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268) (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268 : Int) * 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 = (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268 : Int) * 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F01LogY ^ 2) * q11EdgeS000G018082F01LogH1)) = q11EdgeS000G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 0 5 q11EdgeS000G018082F01LogH1 q11EdgeS000G018082F01LogH0 q11EdgeS000G018082F01LogH1_exact hBridge32
theorem q11EdgeS000G018082F01LogP0_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F01LogP0 := by
  have hBridge1 : q11EdgeS000G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082F01LogP1_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F01LogP1 := by
  have hBridge1 : q11EdgeS000G018082F01LogP1 = N3.frac (2607009285980583375241) (4613750956153150548750729) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2607009285980583375241 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 1 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP0 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2607009285980583375241 : Int) * 4613750956153150548750729 = (2607009285980583375241 : Int) * 4613750956153150548750729 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP0 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 0 q11EdgeS000G018082F01LogP0 q11EdgeS000G018082F01LogP1 q11EdgeS000G018082F01LogP0_exact hBridge19
theorem q11EdgeS000G018082F01LogP2_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F01LogP2 := by
  have hBridge1 : q11EdgeS000G018082F01LogP2 = N3.frac (6796497417188991153901395981169031811808081) (21286697885404110917444656149476497420062578031441) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP1 = N3.frac (2607009285980583375241) (4613750956153150548750729) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21286697885404110917444656149476497420062578031441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2607009285980583375241 : Int) * (2607009285980583375241 : Int) * (21286697885404110917444656149476497420062578031441 : Int) = (6796497417188991153901395981169031811808081 : Int) * 4613750956153150548750729 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP1 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (6796497417188991153901395981169031811808081) (21286697885404110917444656149476497420062578031441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21286697885404110917444656149476497420062578031441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21286697885404110917444656149476497420062578031441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6796497417188991153901395981169031811808081 : Int) * 21286697885404110917444656149476497420062578031441 = (6796497417188991153901395981169031811808081 : Int) * 21286697885404110917444656149476497420062578031441 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP1 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 1 q11EdgeS000G018082F01LogP1 q11EdgeS000G018082F01LogP2 q11EdgeS000G018082F01LogP1_exact hBridge19
theorem q11EdgeS000G018082F01LogP3_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F01LogP3 := by
  have hBridge1 : q11EdgeS000G018082F01LogP3 = N3.frac (17718531878754750915167723133449673244360441895998954585899122521) (98211522722126464653930941592009443505251457731829023259070109522633670489) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP2 = N3.frac (6796497417188991153901395981169031811808081) (21286697885404110917444656149476497420062578031441) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (21286697885404110917444656149476497420062578031441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98211522722126464653930941592009443505251457731829023259070109522633670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6796497417188991153901395981169031811808081 : Int) * (2607009285980583375241 : Int) * (98211522722126464653930941592009443505251457731829023259070109522633670489 : Int) = (17718531878754750915167723133449673244360441895998954585899122521 : Int) * 21286697885404110917444656149476497420062578031441 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP2 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (17718531878754750915167723133449673244360441895998954585899122521) (98211522722126464653930941592009443505251457731829023259070109522633670489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98211522722126464653930941592009443505251457731829023259070109522633670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98211522722126464653930941592009443505251457731829023259070109522633670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17718531878754750915167723133449673244360441895998954585899122521 : Int) * 98211522722126464653930941592009443505251457731829023259070109522633670489 = (17718531878754750915167723133449673244360441895998954585899122521 : Int) * 98211522722126464653930941592009443505251457731829023259070109522633670489 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP2 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 2 q11EdgeS000G018082F01LogP2 q11EdgeS000G018082F01LogP3 q11EdgeS000G018082F01LogP2_exact hBridge19
theorem q11EdgeS000G018082F01LogP4_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F01LogP4 := by
  have hBridge1 : q11EdgeS000G018082F01LogP4 = N3.frac (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561) (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP3 = N3.frac (17718531878754750915167723133449673244360441895998954585899122521) (98211522722126464653930941592009443505251457731829023259070109522633670489) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (98211522722126464653930941592009443505251457731829023259070109522633670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17718531878754750915167723133449673244360441895998954585899122521 : Int) * (2607009285980583375241 : Int) * (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 : Int) = (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561 : Int) * 98211522722126464653930941592009443505251457731829023259070109522633670489 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP3 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561) (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561 : Int) * 453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 = (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561 : Int) * 453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP3 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 3 q11EdgeS000G018082F01LogP3 q11EdgeS000G018082F01LogP4 q11EdgeS000G018082F01LogP3_exact hBridge19
theorem q11EdgeS000G018082F01LogP5_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F01LogP5 := by
  have hBridge1 : q11EdgeS000G018082F01LogP5 = N3.frac (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201) (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP4 = N3.frac (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561) (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46192377141856627667689092173671991840082823167335812038493262866848044511382376902561 : Int) * (2607009285980583375241 : Int) * (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 : Int) = (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201 : Int) * 453123506864467847248512448956825164675535064675051706832763327047065404902482546774459030784536481 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP4 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201) (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201 : Int) * 2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 = (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201 : Int) * 2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP4 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 4 q11EdgeS000G018082F01LogP4 q11EdgeS000G018082F01LogP5 q11EdgeS000G018082F01LogP4_exact hBridge19
theorem q11EdgeS000G018082F01LogP6_exact : (q11EdgeS000G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F01LogP6 := by
  have hBridge1 : q11EdgeS000G018082F01LogP6 = N3.frac (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441) (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121) := rfl
  have hBridge2 : q11EdgeS000G018082F01LogP5 = N3.frac (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201) (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649) := rfl
  have hBridge3 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hInt4 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge8 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge10 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge9.trans hBridge8
  have hInt11 : (2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120423956150337467556620346405672110993798594281633395751781014414217855043280052220378003064763464356892201 : Int) * (2607009285980583375241 : Int) * (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 : Int) = (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441 : Int) * 2090599013051407206402234250671798362486195639059198478148992906683348609573770805257348522620968472056269321712985875844649 * 4613750956153150548750729 := rfl
  have hBridge15 : (q11EdgeS000G018082F01LogP5 * (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441) (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441 : Int) * 9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 = (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441 : Int) * 9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 := rfl
  have hBridge19 : (q11EdgeS000G018082F01LogP5 * (q11EdgeS000G018082F01LogY ^ 2)) = q11EdgeS000G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01LogY ^ 2) 5 q11EdgeS000G018082F01LogP5 q11EdgeS000G018082F01LogP6 q11EdgeS000G018082F01LogP5_exact hBridge19
def q11EdgeS000G018082F01LogPositive : QI := ⟨((2996211098043 : Rat) / 1099511627776), ((2996211098045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F01LogPositive_exact : logPos q11EdgeS000G018082F01LogArgument q11EdgeS000G018082F01LogK = q11EdgeS000G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082F01LogArgument q11EdgeS000G018082F01LogK q11EdgeS000G018082F01LogDown q11EdgeS000G018082F01LogUp q11EdgeS000G018082F01LogY q11EdgeS000G018082F01LogH0 q11EdgeS000G018082F01LogP6 q11EdgeS000G018082F01LogPositive
    q11EdgeS000G018082F01LogDown_exact q11EdgeS000G018082F01LogUp_exact q11EdgeS000G018082F01LogY_exact q11EdgeS000G018082F01LogH0_exact q11EdgeS000G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01LogDown = N3.frac (1048452747197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082F01LogUp = N3.frac (524226373599) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G018082F01LogY = N3.frac (-51058880579) (2147964374973) := rfl
  have hBridge7 : q11EdgeS000G018082F01LogH0 = N3.frac (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268) (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565) := rfl
  have hBridge8 : q11EdgeS000G018082F01LogP6 = N3.frac (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441) (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048452747197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048452747196 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147964374973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147964374972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51058880579 : Int) * 1 < (0 : Int) * 2147964374973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51058880578 rfl
  have hBridge16 : q11EdgeS000G018082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082F01LogY) = N3.frac (51058880579) (2147964374973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51058880579) (2147964374973))
  have hInt18 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51058880579 : Int) * (38334870059460606072447076987596906625875000520868938574678035138325198903481877933021032022951791207229170316659020736030268 : Int) * (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) = (-1957335552377481714608037526207329519600365482976609931994972269502112076879302952672776234755230294324056448683544554024054136341365172 : Int) * 2147964374973 * 38327648572609132117374294595649636645580253382751972099398203289194724508852464763051389581384421987698270898071407723818565 := rfl
  have hBridge22 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0) = N3.frac (-1957335552377481714608037526207329519600365482976609931994972269502112076879302952672776234755230294324056448683544554024054136341365172) (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1957335552377481714608037526207329519600365482976609931994972269502112076879302952672776234755230294324056448683544554024054136341365172 : Int) * (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) = (-3914671104754963429216075052414659039200730965953219863989944539004224153758605905345552469510460588648112897367089108048108272682730344 : Int) * 1 * 82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) = N3.frac (-3914671104754963429216075052414659039200730965953219863989944539004224153758605905345552469510460588648112897367089108048108272682730344) (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20718197242404777959836612341174391322255935449837671523884800400123891192715126316303438155393323713819141683464403367766322599076368592632856585654276817898733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51058880579 : Int) * (313946371938448363185267601057358682579672093937606776091417896805450521862011789751237147941461806513301721945467838877769395441 : Int) * (20718197242404777959836612341174391322255935449837671523884800400123891192715126316303438155393323713819141683464403367766322599076368592632856585654276817898733 : Int) = (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 2147964374973 * 9645503195398762861750153066873674501729817870645259936581686750932075740311238803153726235835952503721907585671617515807009728456580130804629499121 := rfl
  have hBridge32 : ((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) = N3.frac (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339) (20718197242404777959836612341174391322255935449837671523884800400123891192715126316303438155393323713819141683464403367766322599076368592632856585654276817898733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147964374973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51058880579 : Int) * (-51058880579 : Int) * (4613750956153150548750729 : Int) = (2607009285980583375241 : Int) * 2147964374973 * 2147964374973 := rfl
  have hBridge37 : (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) = N3.frac (2607009285980583375241) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082F01LogY ^ 2) = (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogY) := pow_two q11EdgeS000G018082F01LogY
  have hBridge39 : (q11EdgeS000G018082F01LogY ^ 2) = N3.frac (2607009285980583375241) (4613750956153150548750729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4613750956153150548750729 - (2607009285980583375241 : Int) * 1) * (4613750956153150548750729 : Int) = (4611143946867169965375488 : Int) * 1 * 4613750956153150548750729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2)) = N3.frac (4611143946867169965375488) (4613750956153150548750729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20718197242404777959836612341174391322255935449837671523884800400123891192715126316303438155393323713819141683464403367766322599076368592632856585654276817898733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4613750956153150548750729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20706490383254157247454264496481797194615647746962202225994701935112400894410359119158435499447724080821375920938675580419726073255480267803439689656749864779776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611143946867169965375488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 4613750956153150548750729 * (20706490383254157247454264496481797194615647746962202225994701935112400894410359119158435499447724080821375920938675580419726073255480267803439689656749864779776 : Int) = (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 20718197242404777959836612341174391322255935449837671523884800400123891192715126316303438155393323713819141683464403367766322599076368592632856585654276817898733 * (4611143946867169965375488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))) = N3.frac (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339) (20706490383254157247454264496481797194615647746962202225994701935112400894410359119158435499447724080821375920938675580419726073255480267803439689656749864779776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20706490383254157247454264496481797194615647746962202225994701935112400894410359119158435499447724080821375920938675580419726073255480267803439689656749864779776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * (10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 : Int) = (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 1 * 20706490383254157247454264496481797194615647746962202225994701935112400894410359119158435499447724080821375920938675580419726073255480267803439689656749864779776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2)))) = N3.frac (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339) (10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G018082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G018082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524226373599 : Int) * 1099511627776 - (1048452747197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048452747197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048452747197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048452747197 : Int) = (1 : Int) * 1099511627776 * (1048452747197 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) / q11EdgeS000G018082F01LogDown) = N3.frac (1) (1048452747197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3914671104754963429216075052414659039200730965953219863989944539004224153758605905345552469510460588648112897367089108048108272682730344 : Int) * 10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 - (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745) * (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) = (-27076667952999999955553469764358810142814761776532445342778708624267247376504798315631430900925988961568589939707110319761991546646511869396027099090784049330453 : Int) * 82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 * 10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) = N3.frac (-27076667952999999955553469764358810142814761776532445342778708624267247376504798315631430900925988961568589939707110319761991546646511869396027099090784049330453) (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27076667952999999955553469764358810142814761776532445342778708624267247376504798315631430900925988961568589939707110319761991546646511869396027099090784049330453 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) * (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Int) = (147983010213457722976488322003774867973061541993474307809189324008079185912600461909700644260713703890323332372765478158654251982158008063300735315933773001440513747093210612987 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogK : Rat) * L2.lo)) = N3.frac (147983010213457722976488322003774867973061541993474307809189324008079185912600461909700644260713703890323332372765478158654251982158008063300735315933773001440513747093210612987) (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3914671104754963429216075052414659039200730965953219863989944539004224153758605905345552469510460588648112897367089108048108272682730344 : Int) * 10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 + (16029750313015551714434598494545491103004245097339134257512898779772843792045688689598473654251654061452276995808705935545240939723046040339 : Int) * 82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745) * (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) = (-27076667952999999953790197229927099454226955942132441321448241663559942608178379449856418083800963205712757837739428373002241077107554216486050595721248984893163 : Int) * 82326423710449170076327856765041343542318345280193808689166996357514339194146208880238184566457514090845194744488786682614188575078773745 * 10353245191627078623727132248240898597307823873481101112997350967556200447205179559579217749723862040410687960469337790209863036627740133901719844828374932389888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) = N3.frac (-27076667952999999953790197229927099454226955942132441321448241663559942608178379449856418083800963205712757837739428373002241077107554216486050595721248984893163) (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048452747197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27076667952999999953790197229927099454226955942132441321448241663559942608178379449856418083800963205712757837739428373002241077107554216486050595721248984893163 : Int) * 1048452747197 + (1 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) * (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) = (-27076667952456886792933081337782710382488652054871526502889365455132443786283095926236717918502263250405216904731598432123397559605272071130980888674503215646443 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 * 1048452747197 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) / q11EdgeS000G018082F01LogDown)) = N3.frac (-27076667952456886792933081337782710382488652054871526502889365455132443786283095926236717918502263250405216904731598432123397559605272071130980888674503215646443) (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27076667952456886792933081337782710382488652054871526502889365455132443786283095926236717918502263250405216904731598432123397559605272071130980888674503215646443 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840) * (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Int) = (147983010213509518284114865274718896546817385996796328962763033917642312079428724200870485748675364772726782474609766177503524265554203867144349520195017170975424746950373325573 : Int) * 569428485539489324304992273653249422851930313041460561214854303215591024596284875776856976234812412222587837825813578461542467014525707364594591465560621281443840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) / q11EdgeS000G018082F01LogDown)) + ((q11EdgeS000G018082F01LogK : Rat) * L2.hi)) = N3.frac (147983010213509518284114865274718896546817385996796328962763033917642312079428724200870485748675364772726782474609766177503524265554203867144349520195017170975424746950373325573) (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996211098043 : Int) * 54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 ≤ (147983010213457722976488322003774867973061541993474307809189324008079185912600461909700644260713703890323332372765478158654251982158008063300735315933773001440513747093210612987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25268269108298996193611660380143842620922331965096374371265891030290405892486797093226713897274249260904752161709799700980279471472595685300795975297812788161189483335135526912 rfl
  have hInt115 : (147983010213457722976488322003774867973061541993474307809189324008079185912600461909700644260713703890323332372765478158654251982158008063300735315933773001440513747093210612987 : Int) * 1099511627776 < ((2996211098043 : Int)+1) * 54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29036663060612873266016661615901214947811866895211372631798674934941587267406703785761263725216863660103151683678000368975781607030603640698901849710638795838810516664864473087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogK : Rat) * L2.lo))) = N3.frac (2996211098043) 1099511627776 := root129_rdn_cert (2996211098043 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996211098045 : Int)-1) * 54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 < (147983010213509518284114865274718896546817385996796328962763033917642312079428724200870485748675364772726782474609766177503524265554203867144349520195017170975424746950373325573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27912879939006385673751599701442499137511963176923689631175925781660419538224981922862401366705072977102947609059538341015844203082447429536630546608663516397867091659637915647 rfl
  have hInt119 : (147983010213509518284114865274718896546817385996796328962763033917642312079428724200870485748675364772726782474609766177503524265554203867144349520195017170975424746950373325573 : Int) * 1099511627776 ≤ (2996211098045 : Int) * 54304932168911869459628321996045057568734198860307747003064565965231993159893500878987977622491112921007903845387800069956061078503199325999697825008451584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26392052229905483785876722294602558431222235683384057371888640183571573621668518956125576255786039943904956236328261728940216875420751896463067278399788067602132908340362084352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) / q11EdgeS000G018082F01LogDown)) + ((q11EdgeS000G018082F01LogK : Rat) * L2.hi))) = N3.frac (2996211098045) 1099511627776 := root129_rup_cert (2996211098045 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082F01LogPositive.lo = N3.frac (2996211098043) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G018082F01LogPositive.hi = N3.frac (2996211098045) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996211098043 : Int) * 1099511627776 = (2996211098043 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogK : Rat) * L2.lo))) = q11EdgeS000G018082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996211098045 : Int) * 1099511627776 = (2996211098045 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082F01LogY * q11EdgeS000G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F01LogY) * q11EdgeS000G018082F01LogP6) / ((1 : Rat) - (q11EdgeS000G018082F01LogY ^ 2))))) + ((q11EdgeS000G018082F01LogUp - q11EdgeS000G018082F01LogDown) / q11EdgeS000G018082F01LogDown)) + ((q11EdgeS000G018082F01LogK : Rat) * L2.hi))) = q11EdgeS000G018082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082F01LogValue : QI := ⟨((2996211098043 : Rat) / 1099511627776), ((2996211098045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F01LogValue_exact : logI q11EdgeS000G018082F01LogArgument = q11EdgeS000G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082F01LogArgument q11EdgeS000G018082F01LogK q11EdgeS000G018082F01LogPositive q11EdgeS000G018082F01LogValue q11EdgeS000G018082F01LogK_exact q11EdgeS000G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01LogArgument = N3.frac (976840994122754395429337310687552186041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (976840994122754395429337310687552186041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976840994122754395429337310687552186040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F01LogPositive.lo = N3.frac (2996211098043) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082F01LogPositive.hi = N3.frac (2996211098045) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082F01LogValue.lo = N3.frac (2996211098043) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082F01LogValue.hi = N3.frac (2996211098045) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996211098043 : Int) * 1099511627776 = (2996211098043 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082F01LogPositive.lo = q11EdgeS000G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996211098045 : Int) * 1099511627776 = (2996211098045 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082F01LogPositive.hi = q11EdgeS000G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082F01AtanMagnitude : Rat := ((31253374407987169429 : Rat) / 259965838000000000)
def q11EdgeS000G018082F01AtanReduced : Rat := ((259965838000000000 : Rat) / 31253374407987169429)
def q11EdgeS000G018082F01AtanRatio : Rat := ((259965838000000000 : Rat) / 31253374407987169429)
def q11EdgeS000G018082F01AtanDown : Rat := ((9145747207 : Rat) / 1099511627776)
def q11EdgeS000G018082F01AtanUp : Rat := ((1143218401 : Rat) / 137438953472)
def q11EdgeS000G018082F01AtanIndex : Nat := 0
theorem q11EdgeS000G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082F01AtanArgument = q11EdgeS000G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082F01AtanArgument = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (31253374407987169429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31253374407987169429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082F01AtanMagnitude = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31253374407987169429 : Int) * 259965838000000000 = (31253374407987169429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082F01AtanArgument = q11EdgeS000G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082F01AtanMagnitude = q11EdgeS000G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G018082F01AtanMagnitude = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (31253374407987169429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30993408569987169428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (31253374407987169429 : Int) = (259965838000000000 : Int) * 1 * (31253374407987169429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082F01AtanMagnitude) = N3.frac (259965838000000000) (31253374407987169429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082F01AtanReduced = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hInt14 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 31253374407987169429 = (259965838000000000 : Int) * 31253374407987169429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082F01AtanMagnitude) = q11EdgeS000G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082F01AtanIndex_exact : atIdx q11EdgeS000G018082F01AtanReduced = q11EdgeS000G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G018082F01AtanReduced = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31253374407987169429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31253374407987169428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 31253374407987169429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29173647703987169428 rfl
  have hBridge13 : q11EdgeS000G018082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082F01AtanIndex]
theorem q11EdgeS000G018082F01AtanRatio_exact : (q11EdgeS000G018082F01AtanReduced - (q11EdgeS000G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082F01AtanReduced * ((q11EdgeS000G018082F01AtanIndex : Rat) / 4)) = q11EdgeS000G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G018082F01AtanReduced = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 31253374407987169429) * (31253374407987169429 : Int) = (259965838000000000 : Int) * 31253374407987169429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082F01AtanReduced - ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (31253374407987169429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31253374407987169429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082F01AtanReduced * ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082F01AtanReduced * ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (31253374407987169429 : Int) = (259965838000000000 : Int) * 31253374407987169429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F01AtanReduced - ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F01AtanReduced * ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (31253374407987169429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082F01AtanRatio = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hInt35 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31253374407987169429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 31253374407987169429 = (259965838000000000 : Int) * 31253374407987169429 := rfl
  have hBridge38 : ((q11EdgeS000G018082F01AtanReduced - ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F01AtanReduced * ((q11EdgeS000G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082F01AtanDown_exact : rdn q11EdgeS000G018082F01AtanRatio = q11EdgeS000G018082F01AtanDown := by
  have hBridge1 : q11EdgeS000G018082F01AtanRatio = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hInt2 : 0 < (31253374407987169429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9145747207 : Int) * 31253374407987169429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4357982990887465197 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((9145747207 : Int)+1) * 31253374407987169429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26895391417099704231 rfl
  have hBridge5 : (rdn q11EdgeS000G018082F01AtanRatio) = N3.frac (9145747207) 1099511627776 := root129_rdn_cert (9145747207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9145747207 : Int) * 1099511627776 = (9145747207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082F01AtanRatio) = q11EdgeS000G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082F01AtanUp_exact : rup q11EdgeS000G018082F01AtanRatio = q11EdgeS000G018082F01AtanUp := by
  have hBridge1 : q11EdgeS000G018082F01AtanRatio = N3.frac (259965838000000000) (31253374407987169429) := rfl
  have hInt2 : 0 < (31253374407987169429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9145747208 : Int)-1) * 31253374407987169429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4357982990887465196 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (9145747208 : Int) * 31253374407987169429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26895391417099704232 rfl
  have hBridge5 : (rup q11EdgeS000G018082F01AtanRatio) = N3.frac (9145747208) 1099511627776 := root129_rup_cert (9145747208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F01AtanUp = N3.frac (1143218401) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9145747208 : Int) * 137438953472 = (1143218401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082F01AtanRatio) = q11EdgeS000G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082F01AtanH0 : Rat := ((8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G018082F01AtanH1 : Rat := ((2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G018082F01AtanH2 : Rat := ((1224364506954765664137356716642559234813406133008006496044545101910265496213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G018082F01AtanH3 : Rat := ((144680876278994046447108467767932935386851582921439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G018082F01AtanH4 : Rat := ((13297431213533151787060295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F01AtanP1 : Rat := ((83644691974348300849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082F01AtanP2 : Rat := ((6996434495483607051133896685333414120801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082F01AtanP3 : Rat := ((585214608293431270033299082676545350252361585137517576860049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082F01AtanP4 : Rat := ((48950095649592955134390723045972141625067889892777934051828051865319503820881601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082F01AtanP5 : Rat := ((4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082F01AtanP6 : Rat := ((342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082F01AtanH6_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 6 0 = q11EdgeS000G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082F01AtanH5_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 5 1 = q11EdgeS000G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83644691974348300849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH6)) = q11EdgeS000G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 5 0 q11EdgeS000G018082F01AtanH6 q11EdgeS000G018082F01AtanH5 q11EdgeS000G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eddbe766da22e537 : q11EdgeS000G018082F01AtanH4 = N3.frac (13297431213533151787060295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanH4_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 4 2 = q11EdgeS000G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH4 = N3.frac (13297431213533151787060295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eddbe766da22e537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83644691974348300849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-83644691974348300849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH5) = N3.frac (-83644691974348300849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-83644691974348300849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297431213533151787060295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH5)) = N3.frac (13297431213533151787060295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297431213533151787060295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297431213533151787060295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH5)) = q11EdgeS000G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 4 1 q11EdgeS000G018082F01AtanH5 q11EdgeS000G018082F01AtanH4 q11EdgeS000G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af937d31735aca7a : q11EdgeS000G018082F01AtanH3 = N3.frac (144680876278994046447108467767932935386851582921439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanH3_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 3 3 = q11EdgeS000G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH3 = N3.frac (144680876278994046447108467767932935386851582921439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af937d31735aca7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH4 = N3.frac (13297431213533151787060295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eddbe766da22e537
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83644691974348300849 : Int) * (13297431213533151787060295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1112259537906065008047238711297651297962690455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH4) = N3.frac (-1112259537906065008047238711297651297962690455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1112259537906065008047238711297651297962690455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144680876278994046447108467767932935386851582921439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH4)) = N3.frac (144680876278994046447108467767932935386851582921439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144680876278994046447108467767932935386851582921439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144680876278994046447108467767932935386851582921439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH4)) = q11EdgeS000G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 3 2 q11EdgeS000G018082F01AtanH4 q11EdgeS000G018082F01AtanH3 q11EdgeS000G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54f8cbf612cee0a7 : q11EdgeS000G018082F01AtanH2 = N3.frac (1224364506954765664137356716642559234813406133008006496044545101910265496213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanH2_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 2 4 = q11EdgeS000G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH2 = N3.frac (1224364506954765664137356716642559234813406133008006496044545101910265496213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54f8cbf612cee0a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH3 = N3.frac (144680876278994046447108467767932935386851582921439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af937d31735aca7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-83644691974348300849 : Int) * (144680876278994046447108467767932935386851582921439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-12101787330935252773690274456659331008041505359488386745599117104001711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH3) = N3.frac (-12101787330935252773690274456659331008041505359488386745599117104001711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-12101787330935252773690274456659331008041505359488386745599117104001711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224364506954765664137356716642559234813406133008006496044545101910265496213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH3)) = N3.frac (1224364506954765664137356716642559234813406133008006496044545101910265496213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224364506954765664137356716642559234813406133008006496044545101910265496213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224364506954765664137356716642559234813406133008006496044545101910265496213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH3)) = q11EdgeS000G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 2 3 q11EdgeS000G018082F01AtanH3 q11EdgeS000G018082F01AtanH2 q11EdgeS000G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fbe338121f41e47d : q11EdgeS000G018082F01AtanH1 = N3.frac (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanH1_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 1 5 = q11EdgeS000G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH1 = N3.frac (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbe338121f41e47d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH2 = N3.frac (1224364506954765664137356716642559234813406133008006496044545101910265496213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54f8cbf612cee0a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83644691974348300849 : Int) * (1224364506954765664137356716642559234813406133008006496044545101910265496213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-102411592048556201925378552275541956852038949172235477150145520018604426620110785488608394184837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH2) = N3.frac (-102411592048556201925378552275541956852038949172235477150145520018604426620110785488608394184837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-102411592048556201925378552275541956852038949172235477150145520018604426620110785488608394184837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH2)) = N3.frac (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH2)) = q11EdgeS000G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 1 4 q11EdgeS000G018082F01AtanH2 q11EdgeS000G018082F01AtanH1 q11EdgeS000G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f8547f3aede8ae7 : q11EdgeS000G018082F01AtanH0 = N3.frac (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanH0_exact : hsum (-q11EdgeS000G018082F01AtanDown ^ 2) 0 6 = q11EdgeS000G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge8 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (-83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F01AtanH0 = N3.frac (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f8547f3aede8ae7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F01AtanH1 = N3.frac (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbe338121f41e47d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83644691974348300849 : Int) * (2466962614896602588964324692073557150409271684372761713811682911514645178850019724491032602017560443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-206348328035259152586231617272366959517429601598977372972617251513597297959013382190603984634657546941831379897205716107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH1) = N3.frac (-206348328035259152586231617272366959517429601598977372972617251513597297959013382190603984634657546941831379897205716107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-206348328035259152586231617272366959517429601598977372972617251513597297959013382190603984634657546941831379897205716107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH1)) = N3.frac (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F01AtanDown ^ 2)) * q11EdgeS000G018082F01AtanH1)) = q11EdgeS000G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F01AtanDown ^ 2) 0 5 q11EdgeS000G018082F01AtanH1 q11EdgeS000G018082F01AtanH0 q11EdgeS000G018082F01AtanH1_exact hBridge33
theorem q11EdgeS000G018082F01AtanP0_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cefb495162b9e82c : q11EdgeS000G018082F01AtanP1 = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP1_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP1 = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cefb495162b9e82c
  have hBridge2 : q11EdgeS000G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP0 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83644691974348300849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (83644691974348300849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP0 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 0 q11EdgeS000G018082F01AtanP0 q11EdgeS000G018082F01AtanP1 q11EdgeS000G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_17d52550e83ee6d8 : q11EdgeS000G018082F01AtanP2 = N3.frac (6996434495483607051133896685333414120801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP2_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP2 = N3.frac (6996434495483607051133896685333414120801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17d52550e83ee6d8
  have hBridge2 : q11EdgeS000G018082F01AtanP1 = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cefb495162b9e82c
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83644691974348300849 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6996434495483607051133896685333414120801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP1 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (6996434495483607051133896685333414120801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6996434495483607051133896685333414120801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6996434495483607051133896685333414120801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP1 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 1 q11EdgeS000G018082F01AtanP1 q11EdgeS000G018082F01AtanP2 q11EdgeS000G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8898824045678959 : q11EdgeS000G018082F01AtanP3 = N3.frac (585214608293431270033299082676545350252361585137517576860049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP3_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP3 = N3.frac (585214608293431270033299082676545350252361585137517576860049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8898824045678959
  have hBridge2 : q11EdgeS000G018082F01AtanP2 = N3.frac (6996434495483607051133896685333414120801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17d52550e83ee6d8
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6996434495483607051133896685333414120801 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (585214608293431270033299082676545350252361585137517576860049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP2 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (585214608293431270033299082676545350252361585137517576860049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585214608293431270033299082676545350252361585137517576860049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (585214608293431270033299082676545350252361585137517576860049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP2 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 2 q11EdgeS000G018082F01AtanP2 q11EdgeS000G018082F01AtanP3 q11EdgeS000G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13621ae8a95a7345 : q11EdgeS000G018082F01AtanP4 = N3.frac (48950095649592955134390723045972141625067889892777934051828051865319503820881601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP4_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP4 = N3.frac (48950095649592955134390723045972141625067889892777934051828051865319503820881601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13621ae8a95a7345
  have hBridge2 : q11EdgeS000G018082F01AtanP3 = N3.frac (585214608293431270033299082676545350252361585137517576860049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8898824045678959
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585214608293431270033299082676545350252361585137517576860049 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48950095649592955134390723045972141625067889892777934051828051865319503820881601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP3 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (48950095649592955134390723045972141625067889892777934051828051865319503820881601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48950095649592955134390723045972141625067889892777934051828051865319503820881601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48950095649592955134390723045972141625067889892777934051828051865319503820881601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP3 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 3 q11EdgeS000G018082F01AtanP3 q11EdgeS000G018082F01AtanP4 q11EdgeS000G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_944292b42c9b6adf : q11EdgeS000G018082F01AtanP5 = N3.frac (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP5_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP5 = N3.frac (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_944292b42c9b6adf
  have hBridge2 : q11EdgeS000G018082F01AtanP4 = N3.frac (48950095649592955134390723045972141625067889892777934051828051865319503820881601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13621ae8a95a7345
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48950095649592955134390723045972141625067889892777934051828051865319503820881601 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP4 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP4 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 4 q11EdgeS000G018082F01AtanP4 q11EdgeS000G018082F01AtanP5 q11EdgeS000G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ee1025c7bba5f9e : q11EdgeS000G018082F01AtanP6 = N3.frac (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanP6_exact : (q11EdgeS000G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G018082F01AtanP6 = N3.frac (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ee1025c7bba5f9e
  have hBridge2 : q11EdgeS000G018082F01AtanP5 = N3.frac (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_944292b42c9b6adf
  have hBridge3 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9145747207 : Int) * (9145747207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (83644691974348300849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F01AtanDown ^ 2) = (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanDown) := pow_two q11EdgeS000G018082F01AtanDown
  have hBridge10 : (q11EdgeS000G018082F01AtanDown ^ 2) = N3.frac (83644691974348300849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4094415672725089530569898236121210025548543409877917566681536223285863750658864401606042179556779249 : Int) * (83644691974348300849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F01AtanP5 * (q11EdgeS000G018082F01AtanDown ^ 2)) = N3.frac (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F01AtanP5 * (q11EdgeS000G018082F01AtanDown ^ 2)) = q11EdgeS000G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F01AtanDown ^ 2) 5 q11EdgeS000G018082F01AtanP5 q11EdgeS000G018082F01AtanP6 q11EdgeS000G018082F01AtanP5_exact hBridge19
def q11EdgeS000G018082F01AtanSeries : QI := ⟨((1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Rat) / (45045 * 2 ^ 520)), ((1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082F01AtanShifted : QI := ⟨((1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Rat) / (45045 * 2 ^ 520)), ((1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082F01AtanPositive : QI := ⟨((4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G018082F01AtanValue : QI := ⟨((1717963289891 : Rat) / 1099511627776), ((1717963289893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd0de4070ab4e7e5 : q11EdgeS000G018082F01AtanSeries.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f43e3ef60e1234aa : q11EdgeS000G018082F01AtanSeries.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanSeries_exact : atser q11EdgeS000G018082F01AtanRatio = q11EdgeS000G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082F01AtanRatio q11EdgeS000G018082F01AtanDown q11EdgeS000G018082F01AtanUp q11EdgeS000G018082F01AtanH0 q11EdgeS000G018082F01AtanP6 q11EdgeS000G018082F01AtanSeries
    q11EdgeS000G018082F01AtanDown_exact q11EdgeS000G018082F01AtanUp_exact q11EdgeS000G018082F01AtanH0_exact q11EdgeS000G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01AtanDown = N3.frac (9145747207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082F01AtanUp = N3.frac (1143218401) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G018082F01AtanH0 = N3.frac (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f8547f3aede8ae7
  have hBridge7 : q11EdgeS000G018082F01AtanP6 = N3.frac (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ee1025c7bba5f9e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9145747207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9145747207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9145747207 : Int) * (8947289479243103004005173699373163777592913142551660494585262053161830412990395726009530545131042928378462659505672858831733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (81829647765008093772893627174591970269673954556485441821565399046067896018614568228976401238513423311214425907127799549316027367719731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) = N3.frac (81829647765008093772893627174591970269673954556485441821565399046067896018614568228976401238513423311214425907127799549316027367719731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9145747207 : Int) * (342476137760034195421060449463983040124653203822411913170014536424696552751587772339024035786733661580789484182132282401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) = N3.frac (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat)) = N3.frac (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((81829647765008093772893627174591970269673954556485441821565399046067896018614568228976401238513423311214425907127799549316027367719731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) - ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat))) = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((81829647765008093772893627174591970269673954556485441821565399046067896018614568228976401238513423311214425907127799549316027367719731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3132200180382979978996655794663387536315415970702425478878186962655568263150362033684980932402387433055388629813707001073481004007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1286037661910154636318267031415745543213740205088445555974709191857727167058601473642759647826982347864065518358522535657223817641164792632515692835579234746783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) + ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat))) = N3.frac (1286037661910154636318267031415745543213740205088445555974709191857727167058601473642759647826982347864065518358522535657223817641164792632515692835579234746783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1143218401 : Int) * 1099511627776 - (9145747207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082F01AtanUp - q11EdgeS000G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1286037661910154636318267031415745543213740205088445555974709191857727167058601473642759647826982347864065518358522535657223817641164792632515692835579234746783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) + ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F01AtanUp - q11EdgeS000G018082F01AtanDown)) = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082F01AtanSeries.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd0de4070ab4e7e5
  have hBridge52 : q11EdgeS000G018082F01AtanSeries.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f43e3ef60e1234aa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) - ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat))) = q11EdgeS000G018082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanH0) + ((q11EdgeS000G018082F01AtanDown * q11EdgeS000G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F01AtanUp - q11EdgeS000G018082F01AtanDown)) = q11EdgeS000G018082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f5682ca0187c95b : q11EdgeS000G018082F01AtanShifted.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0142e2ff928d8a4 : q11EdgeS000G018082F01AtanShifted.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanShifted_exact : atanS q11EdgeS000G018082F01AtanReduced = q11EdgeS000G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082F01AtanReduced q11EdgeS000G018082F01AtanRatio q11EdgeS000G018082F01AtanIndex q11EdgeS000G018082F01AtanSeries q11EdgeS000G018082F01AtanShifted
    q11EdgeS000G018082F01AtanIndex_exact q11EdgeS000G018082F01AtanRatio_exact q11EdgeS000G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01AtanSeries.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd0de4070ab4e7e5
  have hBridge5 : q11EdgeS000G018082F01AtanSeries.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f43e3ef60e1234aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082F01AtanSeries.lo) = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082F01AtanSeries.hi) = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082F01AtanShifted.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5682ca0187c95b
  have hBridge17 : q11EdgeS000G018082F01AtanShifted.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0142e2ff928d8a4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082F01AtanSeries.lo) = q11EdgeS000G018082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082F01AtanSeries.hi) = q11EdgeS000G018082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e44fa80399705b80 : q11EdgeS000G018082F01AtanPositive.lo = N3.frac (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed95c386ebf06601 : q11EdgeS000G018082F01AtanPositive.hi = N3.frac (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F01AtanPositive_exact : atanP q11EdgeS000G018082F01AtanMagnitude = q11EdgeS000G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082F01AtanMagnitude q11EdgeS000G018082F01AtanReduced q11EdgeS000G018082F01AtanShifted q11EdgeS000G018082F01AtanPositive
    q11EdgeS000G018082F01AtanReduced_exact q11EdgeS000G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01AtanMagnitude = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (31253374407987169429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30993408569987169428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082F01AtanShifted.lo = N3.frac (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5682ca0187c95b
  have hBridge24 : q11EdgeS000G018082F01AtanShifted.hi = N3.frac (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0142e2ff928d8a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1286037662050773799767250901478329590429773381330891159311052817348177892304926343617895990185301536276560514199416939769587578969490246696989233647201075724703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F01AtanShifted.hi) = N3.frac (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1286037661910154636318267009709598293159688950641620898957433565191894490090792905016923996623894284232056624921604674108678906567321588023526175396355876978273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F01AtanShifted.lo) = N3.frac (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082F01AtanPositive.lo = N3.frac (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44fa80399705b80
  have hBridge46 : q11EdgeS000G018082F01AtanPositive.hi = N3.frac (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed95c386ebf06601
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F01AtanShifted.hi) = q11EdgeS000G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F01AtanShifted.lo) = q11EdgeS000G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082F01AtanValue_exact : atanI q11EdgeS000G018082F01AtanArgument = q11EdgeS000G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082F01AtanArgument q11EdgeS000G018082F01AtanMagnitude q11EdgeS000G018082F01AtanPositive q11EdgeS000G018082F01AtanValue
    q11EdgeS000G018082F01AtanMagnitude_exact q11EdgeS000G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01AtanArgument = N3.frac (31253374407987169429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (31253374407987169429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31253374407987169429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F01AtanPositive.lo = N3.frac (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44fa80399705b80
  have hBridge10 : q11EdgeS000G018082F01AtanPositive.hi = N3.frac (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed95c386ebf06601
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717963289891 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 725168631703421277123712085729495448197978597835737530982028885901972981726092905997258080671517029797075790568887393088980855207829188856784528774328367040112748749737951232 rfl
  have hInt13 : (4607745373927520112775156109196616190591861649354628506933714668128633196990181939263140104522099862259833829513088819951504087816802028084545196808152777881189068449603030557 : Int) * 1099511627776 < ((1717963289891 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2223828966950212933571170512142488628033994221444459537863468307615833955454878400497079945504890025380158023161631474883222971214358961744959141730940471359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G018082F01AtanPositive.lo) = N3.frac (1717963289891) 1099511627776 := root129_rdn_cert (1717963289891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717963289893 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 725168647915707482350475748279088978151855055589514216629858966627792516298195687623617158373159195131248555216882960131260995195338341181385219043102287545878453218101428223 rfl
  have hInt17 : (4607745373930202210481417666170458612768193812868304647795862448258898840732353559725529172654534245541811590530159596256384028865781630837214883280558465009213617795781718499 : Int) * 1099511627776 ≤ (1717963289893 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2223828950737926728344406849592895098080117763690682852215638226890014420882775618870720867803247860045985258513635907840942831226849809420358451462166550854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G018082F01AtanPositive.hi) = N3.frac (1717963289893) 1099511627776 := root129_rup_cert (1717963289893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082F01AtanValue.lo = N3.frac (1717963289891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082F01AtanValue.hi = N3.frac (1717963289893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717963289891 : Int) * 1099511627776 = (1717963289891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082F01AtanPositive.lo) = q11EdgeS000G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717963289893 : Int) * 1099511627776 = (1717963289893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082F01AtanPositive.hi) = q11EdgeS000G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082F01 : EV := ⟨⟨((403169341989 : Rat) / 274877906944), ((1612677367961 : Rat) / 1099511627776)⟩, ⟨((2996211098043 : Rat) / 2199023255552), ((2996211098045 : Rat) / 2199023255552)⟩, ⟨((1717963289891 : Rat) / 1099511627776), ((1717963289893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082F01AtU_exact : edge q11EdgeS000G018082F01U q11EdgeS000G018082Y = q11EdgeS000G018082F01 := by
  refine q11Edge082_exact q11EdgeS000G018082F01U q11EdgeS000G018082Y q11EdgeS000G018082F01LogArgument q11EdgeS000G018082F01AtanArgument q11EdgeS000G018082F01LogValue q11EdgeS000G018082F01AtanValue q11EdgeS000G018082F01
    q11EdgeS000G018082F01LogArgument_exact q11EdgeS000G018082F01AtanArgument_exact q11EdgeS000G018082F01LogValue_exact q11EdgeS000G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F01U = N3.frac (31253374407987169429) (8001610911236605000) := rfl
  have hBridge5 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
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
  have hInt17 : 0 < (8001610911236605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8001610911236604999 rfl
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (31253374407987169429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31253374407987169429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082F01LogValue.lo = N3.frac (2996211098043) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082F01LogValue.hi = N3.frac (2996211098045) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996211098043 : Int) * (2199023255552 : Int) = (2996211098043 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) = N3.frac (2996211098043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996211098045 : Int) * (2199023255552 : Int) = (2996211098045 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) = N3.frac (2996211098045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082F01AtanValue.lo = N3.frac (1717963289891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082F01AtanValue.hi = N3.frac (1717963289893) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996211098043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797187842491 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (797187842491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31253374407987169429 : Int) * (797187842491 : Int) * (17595728475687924425251880960000 : Int) = (24914810114866725995114582407639 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (24914810114866725995114582407639) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1717963289891 : Int) * (13746662871631190957228032 : Int) = (697830884858985536965625 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.lo) = N3.frac (697830884858985536965625) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((24914810114866725995114582407639 : Int) * 13746662871631190957228032 + (697830884858985536965625 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (25808033647486227482430582407639 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.lo)) = N3.frac (25808033647486227482430582407639) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996211098045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797187842493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (797187842493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31253374407987169429 : Int) * (797187842493 : Int) * (17595728475687924425251880960000 : Int) = (24914810114929232743930556746497 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (24914810114929232743930556746497) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1717963289893 : Int) * (13746662871631190957228032 : Int) = (697830884859797930209375 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.hi) = N3.frac (697830884859797930209375) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((24914810114929232743930556746497 : Int) * 13746662871631190957228032 + (697830884859797930209375 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (25808033647549774094598556746497 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.hi)) = N3.frac (25808033647549774094598556746497) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1612677367956 : Int) * 17595728475687924425251880960000 ≤ (25808033647486227482430582407639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4518651180828655035835549220864 rfl
  have hInt80 : (25808033647486227482430582407639 : Int) * 1099511627776 < ((1612677367956 : Int)+1) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13077077294859269389416331739135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.lo))) = N3.frac (1612677367956) 1099511627776 := root129_rdn_cert (1612677367956 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1612677367961 : Int)-1) * 17595728475687924425251880960000 < (25808033647549774094598556746497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4005976262536590989185014300671 rfl
  have hInt84 : (25808033647549774094598556746497 : Int) * 1099511627776 ≤ (1612677367961 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13589752213151333436066866659328 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.hi))) = N3.frac (1612677367961) 1099511627776 := root129_rup_cert (1612677367961 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082F01.g.lo = N3.frac (403169341989) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1612677367956 : Int) * 274877906944 = (403169341989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.lo))) = q11EdgeS000G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082F01.g.hi = N3.frac (1612677367961) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1612677367961 : Int) * 1099511627776 = (1612677367961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F01AtanValue.hi))) = q11EdgeS000G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082F01.l.lo = N3.frac (2996211098043) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996211098043 : Int) * 2199023255552 = (2996211098043 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.lo) = q11EdgeS000G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082F01.l.hi = N3.frac (2996211098045) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996211098045 : Int) * 2199023255552 = (2996211098045 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F01LogValue.hi) = q11EdgeS000G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082F01.a.lo = N3.frac (1717963289891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717963289891 : Int) * 1099511627776 = (1717963289891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082F01AtanValue.lo = q11EdgeS000G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082F01.a.hi = N3.frac (1717963289893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717963289893 : Int) * 1099511627776 = (1717963289893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082F01AtanValue.hi = q11EdgeS000G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082F01_exact : edge (q11EdgeS000G018082X + frequencyEdge 1) q11EdgeS000G018082Y = q11EdgeS000G018082F01 := by
  rw [q11EdgeS000G018082F01U_exact]
  exact q11EdgeS000G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
