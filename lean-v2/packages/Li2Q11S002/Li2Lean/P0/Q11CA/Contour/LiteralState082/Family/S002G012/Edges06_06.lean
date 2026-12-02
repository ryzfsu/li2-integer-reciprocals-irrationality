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
def q11EdgeS002G012082P06U : Rat := ((1750738844690074577001 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082P06LogArgument : Rat := ((3106468679928867907656867375511109078154001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082P06AtanArgument : Rat := ((1750738844690074577001 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082P06U_exact : q11EdgeS002G012082X - pinnedEdge 6 = q11EdgeS002G012082P06U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (32 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (1750738844690074577001 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 6) = N3.frac (1750738844690074577001) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P06U = N3.frac (1750738844690074577001) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1750738844690074577001 : Int) * 1256312950191206245000 = (1750738844690074577001 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 6) = q11EdgeS002G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P06LogArgument_exact : q11EdgeS002G012082P06U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P06LogArgument := by
  have hBridge1 : q11EdgeS002G012082P06U = N3.frac (1750738844690074577001) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1750738844690074577001 : Int) * (1750738844690074577001 : Int) * (1578322228818132263465305328127000025000000 : Int) = (3065086502306737070901242375511109078154001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082P06U * q11EdgeS002G012082P06U) = N3.frac (3065086502306737070901242375511109078154001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06U ^ 2) = (q11EdgeS002G012082P06U * q11EdgeS002G012082P06U) := pow_two q11EdgeS002G012082P06U
  have hBridge8 : (q11EdgeS002G012082P06U ^ 2) = N3.frac (3065086502306737070901242375511109078154001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3065086502306737070901242375511109078154001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P06U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P06LogArgument = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 = (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P06U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P06AtanArgument_exact : q11EdgeS002G012082P06U / q11EdgeS002G012082Y = q11EdgeS002G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P06U = N3.frac (1750738844690074577001) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1750738844690074577001 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (1750738844690074577001 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P06U / q11EdgeS002G012082Y) = N3.frac (1750738844690074577001) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P06AtanArgument = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1750738844690074577001 : Int) * 203426098675000000000 = (1750738844690074577001 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P06U / q11EdgeS002G012082Y) = q11EdgeS002G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P06LogK : Int := 1
def q11EdgeS002G012082P06LogDown : Rat := ((135254321509 : Rat) / 137438953472)
def q11EdgeS002G012082P06LogUp : Rat := ((1082034572073 : Rat) / 1099511627776)
def q11EdgeS002G012082P06LogY : Rat := ((-2184631963 : Rat) / 272693274981)
theorem q11EdgeS002G012082P06LogK_exact : logRed q11EdgeS002G012082P06LogArgument = q11EdgeS002G012082P06LogK := by
  have hBridge1 : q11EdgeS002G012082P06LogArgument = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-456027026423150939884061513204519887153999 : Int) * 3106468679928867907656867375511109078154001 + (897556689577517994047678676938197782121781 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P06LogArgument.num = (3106468679928867907656867375511109078154001 : Int) ∧ q11EdgeS002G012082P06LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-456027026423150939884061513204519887153999) (897556689577517994047678676938197782121781) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3106468679928867907656867375511109078154001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3106468679928867907656867375511109078154001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3106468679928867907656867375511109078154001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3106468679928867907656867375511109078154001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (3106468679928867907656867375511109078154001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3156644457636264526930610656254000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156644457636264526930610656254000049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3106468679928867907656867375511109078154001 : Int) * 3 ≤ (4 : Int) * 3156644457636264526930610656254000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3307171790758454384751840498482672965537997 rfl
  have hBridge42 : (q11EdgeS002G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3156644457636264526930610656254000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156644457636264526930610656254000049999999 rfl
  have hInt45 : (2 : Int) * 3156644457636264526930610656254000050000000 ≤ (3106468679928867907656867375511109078154001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006117124514074669109380814025327134462003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3106468679928867907656867375511109078154001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G012082P06LogDown_exact : rdn (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK) = q11EdgeS002G012082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogArgument = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3106468679928867907656867375511109078154001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK) = N3.frac (3106468679928867907656867375511109078154001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3156644457636264526930610656254000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082034572072 : Int) * 3156644457636264526930610656254000050000000 ≤ (3106468679928867907656867375511109078154001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1845473014732681035728547852179837117131776 rfl
  have hInt18 : (3106468679928867907656867375511109078154001 : Int) * 1099511627776 < ((1082034572072 : Int)+1) * 3156644457636264526930610656254000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311171442903583491202062804074162932868223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK)) = N3.frac (1082034572072) 1099511627776 := root129_rdn_cert (1082034572072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P06LogDown = N3.frac (135254321509) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082034572072 : Int) * 137438953472 = (135254321509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK)) = q11EdgeS002G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P06LogUp_exact : rup (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK) = q11EdgeS002G012082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogArgument = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3106468679928867907656867375511109078154001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (3106468679928867907656867375511109078154001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK) = N3.frac (3106468679928867907656867375511109078154001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3156644457636264526930610656254000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082034572073 : Int)-1) * 3156644457636264526930610656254000050000000 < (3106468679928867907656867375511109078154001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845473014732681035728547852179837117131775 rfl
  have hInt18 : (3106468679928867907656867375511109078154001 : Int) * 1099511627776 ≤ (1082034572073 : Int) * 3156644457636264526930610656254000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311171442903583491202062804074162932868224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK)) = N3.frac (1082034572073) 1099511627776 := root129_rup_cert (1082034572073 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P06LogUp = N3.frac (1082034572073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082034572073 : Int) * 1099511627776 = (1082034572073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P06LogArgument / pow2z q11EdgeS002G012082P06LogK)) = q11EdgeS002G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P06LogY_exact : logCoordinate q11EdgeS002G012082P06LogDown = q11EdgeS002G012082P06LogY := by
  have hBridge1 : q11EdgeS002G012082P06LogDown = N3.frac (135254321509) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135254321509 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-2184631963 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P06LogDown - (1 : Rat)) = N3.frac (-2184631963) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135254321509 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (272693274981 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P06LogDown + (1 : Rat)) = N3.frac (272693274981) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2184631963 : Int) * 137438953472 * (272693274981 : Int) = (-2184631963 : Int) * 137438953472 * (272693274981 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P06LogDown - (1 : Rat)) / (q11EdgeS002G012082P06LogDown + (1 : Rat))) = N3.frac (-2184631963) (272693274981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P06LogDown = ((q11EdgeS002G012082P06LogDown - (1 : Rat)) / (q11EdgeS002G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P06LogDown = N3.frac (-2184631963) (272693274981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt23 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2184631963 : Int) * 272693274981 = (-2184631963 : Int) * 272693274981 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P06LogDown = q11EdgeS002G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P06LogH0 : Rat := ((291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924 : Rat) / 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795)
def q11EdgeS002G012082P06LogH1 : Rat := ((1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041 : Rat) / 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595)
def q11EdgeS002G012082P06LogH2 : Rat := ((10554458267803582925370805866546623980178687595831204561717069037270304 : Rat) / 52769872051989014206316121200961537503534459337024887917709689475971395)
def q11EdgeS002G012082P06LogH3 : Rat := ((20276398657648057498677039177851184170239614445 : Rat) / 141927705385354718785639155919902572837135578239)
def q11EdgeS002G012082P06LogH4 : Rat := ((30297066591474812487196 : Rat) / 272659281472832028684657)
def q11EdgeS002G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P06LogP1 : Rat := ((4772616813761233369 : Rat) / 74361622219863280550361)
def q11EdgeS002G012082P06LogP2 : Rat := ((22777871250996427320591542236079090161 : Rat) / 5529650859169664368271655425450749591057230321)
def q11EdgeS002G012082P06LogP3 : Rat := ((108710051314194167704231990557728223669407756046712782409 : Rat) / 411193808197316993815450295072427564962606176652141983774361216695881)
def q11EdgeS002G012082P06LogP4 : Rat := ((518831418726969548937826113189914481099075654951392647077373335245567005921 : Rat) / 30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041)
def q11EdgeS002G012082P06LogP5 : Rat := ((2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849 : Rat) / 2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801)
def q11EdgeS002G012082P06LogP6 : Rat := ((11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281 : Rat) / 169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161)
theorem q11EdgeS002G012082P06LogH6_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 6 0 = q11EdgeS002G012082P06LogH6 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P06LogH5_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 5 1 = q11EdgeS002G012082P06LogH5 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74361622219863280550361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH6)) = q11EdgeS002G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 5 0 q11EdgeS002G012082P06LogH6 q11EdgeS002G012082P06LogH5 q11EdgeS002G012082P06LogH6_exact hBridge32
theorem q11EdgeS002G012082P06LogH4_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 4 2 = q11EdgeS002G012082P06LogH4 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH4 = N3.frac (30297066591474812487196) (272659281472832028684657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (817977844418496086053971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (1 : Int) * (817977844418496086053971 : Int) = (4772616813761233369 : Int) * 74361622219863280550361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH5) = N3.frac (4772616813761233369) (817977844418496086053971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (817977844418496086053971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272659281472832028684657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 817977844418496086053971 + (4772616813761233369 : Int) * 9) * (272659281472832028684657 : Int) = (30297066591474812487196 : Int) * 9 * 817977844418496086053971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH5)) = N3.frac (30297066591474812487196) (272659281472832028684657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272659281472832028684657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272659281472832028684657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30297066591474812487196 : Int) * 272659281472832028684657 = (30297066591474812487196 : Int) * 272659281472832028684657 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH5)) = q11EdgeS002G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 4 1 q11EdgeS002G012082P06LogH5 q11EdgeS002G012082P06LogH4 q11EdgeS002G012082P06LogH5_exact hBridge32
theorem q11EdgeS002G012082P06LogH3_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 3 3 = q11EdgeS002G012082P06LogH3 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH3 = N3.frac (20276398657648057498677039177851184170239614445) (141927705385354718785639155919902572837135578239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH4 = N3.frac (30297066591474812487196) (272659281472832028684657) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272659281472832028684657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20275386483622102683662736559986081833876511177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (30297066591474812487196 : Int) * (20275386483622102683662736559986081833876511177 : Int) = (144596289422116430614659695014619480443324 : Int) * 74361622219863280550361 * 272659281472832028684657 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH4) = N3.frac (144596289422116430614659695014619480443324) (20275386483622102683662736559986081833876511177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20275386483622102683662736559986081833876511177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141927705385354718785639155919902572837135578239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20275386483622102683662736559986081833876511177 + (144596289422116430614659695014619480443324 : Int) * 7) * (141927705385354718785639155919902572837135578239 : Int) = (20276398657648057498677039177851184170239614445 : Int) * 7 * 20275386483622102683662736559986081833876511177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH4)) = N3.frac (20276398657648057498677039177851184170239614445) (141927705385354718785639155919902572837135578239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141927705385354718785639155919902572837135578239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141927705385354718785639155919902572837135578239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20276398657648057498677039177851184170239614445 : Int) * 141927705385354718785639155919902572837135578239 = (20276398657648057498677039177851184170239614445 : Int) * 141927705385354718785639155919902572837135578239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH4)) = q11EdgeS002G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 3 2 q11EdgeS002G012082P06LogH4 q11EdgeS002G012082P06LogH3 q11EdgeS002G012082P06LogH4_exact hBridge32
theorem q11EdgeS002G012082P06LogH2_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 2 4 = q11EdgeS002G012082P06LogH2 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH2 = N3.frac (10554458267803582925370805866546623980178687595831204561717069037270304) (52769872051989014206316121200961537503534459337024887917709689475971395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH3 = N3.frac (20276398657648057498677039177851184170239614445) (141927705385354718785639155919902572837135578239) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141927705385354718785639155919902572837135578239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10553974410397802841263224240192307500706891867404977583541937895194279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (20276398657648057498677039177851184170239614445 : Int) * (10553974410397802841263224240192307500706891867404977583541937895194279 : Int) = (96771481156016821516325270863295894359145685245395635026228415205 : Int) * 74361622219863280550361 * 141927705385354718785639155919902572837135578239 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH3) = N3.frac (96771481156016821516325270863295894359145685245395635026228415205) (10553974410397802841263224240192307500706891867404977583541937895194279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10553974410397802841263224240192307500706891867404977583541937895194279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52769872051989014206316121200961537503534459337024887917709689475971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10553974410397802841263224240192307500706891867404977583541937895194279 + (96771481156016821516325270863295894359145685245395635026228415205 : Int) * 5) * (52769872051989014206316121200961537503534459337024887917709689475971395 : Int) = (10554458267803582925370805866546623980178687595831204561717069037270304 : Int) * 5 * 10553974410397802841263224240192307500706891867404977583541937895194279 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH3)) = N3.frac (10554458267803582925370805866546623980178687595831204561717069037270304) (52769872051989014206316121200961537503534459337024887917709689475971395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52769872051989014206316121200961537503534459337024887917709689475971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52769872051989014206316121200961537503534459337024887917709689475971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10554458267803582925370805866546623980178687595831204561717069037270304 : Int) * 52769872051989014206316121200961537503534459337024887917709689475971395 = (10554458267803582925370805866546623980178687595831204561717069037270304 : Int) * 52769872051989014206316121200961537503534459337024887917709689475971395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH3)) = q11EdgeS002G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 2 3 q11EdgeS002G012082P06LogH3 q11EdgeS002G012082P06LogH2 q11EdgeS002G012082P06LogH3_exact hBridge32
theorem q11EdgeS002G012082P06LogH1_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 1 5 = q11EdgeS002G012082P06LogH1 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH1 = N3.frac (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041) (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH2 = N3.frac (10554458267803582925370805866546623980178687595831204561717069037270304) (52769872051989014206316121200961537503534459337024887917709689475971395) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52769872051989014206316121200961537503534459337024887917709689475971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (10554458267803582925370805866546623980178687595831204561717069037270304 : Int) * (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) = (50372384989060642276434457998590345980226034132146167181866278040202029384068012077574176 : Int) * 74361622219863280550361 * 52769872051989014206316121200961537503534459337024887917709689475971395 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH2) = N3.frac (50372384989060642276434457998590345980226034132146167181866278040202029384068012077574176) (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 + (50372384989060642276434457998590345980226034132146167181866278040202029384068012077574176 : Int) * 3) * (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) = (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041 : Int) * 3 * 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH2)) = N3.frac (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041) (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041 : Int) * 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 = (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041 : Int) * 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH2)) = q11EdgeS002G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 1 4 q11EdgeS002G012082P06LogH2 q11EdgeS002G012082P06LogH1 q11EdgeS002G012082P06LogH2_exact hBridge32
theorem q11EdgeS002G012082P06LogH0_exact : hsum (q11EdgeS002G012082P06LogY ^ 2) 0 6 = q11EdgeS002G012082P06LogH0 := by
  have hBridge1 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt2 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge6 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge8 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P06LogH0 = N3.frac (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924) (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P06LogH1 = N3.frac (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041) (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595) := rfl
  have hInt19 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4772616813761233369 : Int) * (1308068135758498596020884486799356210379294458983034107759428835929353439712672234865641882041 : Int) * (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) = (6242907978266322020871159457460231899478295797078270553299791189325069760882331362182263119605371187546571026129 : Int) * 74361622219863280550361 * 3924053290120528606135824157024072860099942698846705884776740908953939713049864500560692923595 := rfl
  have hBridge23 : ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH1) = N3.frac (6242907978266322020871159457460231899478295797078270553299791189325069760882331362182263119605371187546571026129) (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 + (6242907978266322020871159457460231899478295797078270553299791189325069760882331362182263119605371187546571026129 : Int) * 1) * (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) = (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924 : Int) * 1 * 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH1)) = N3.frac (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924) (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924 : Int) * 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 = (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924 : Int) * 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P06LogY ^ 2) * q11EdgeS002G012082P06LogH1)) = q11EdgeS002G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 0 5 q11EdgeS002G012082P06LogH1 q11EdgeS002G012082P06LogH0 q11EdgeS002G012082P06LogH1_exact hBridge32
theorem q11EdgeS002G012082P06LogP0_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P06LogP0 := by
  have hBridge1 : q11EdgeS002G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P06LogP1_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P06LogP1 := by
  have hBridge1 : q11EdgeS002G012082P06LogP1 = N3.frac (4772616813761233369) (74361622219863280550361) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4772616813761233369 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 1 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP0 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4772616813761233369 : Int) * 74361622219863280550361 = (4772616813761233369 : Int) * 74361622219863280550361 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP0 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 0 q11EdgeS002G012082P06LogP0 q11EdgeS002G012082P06LogP1 q11EdgeS002G012082P06LogP0_exact hBridge19
theorem q11EdgeS002G012082P06LogP2_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P06LogP2 := by
  have hBridge1 : q11EdgeS002G012082P06LogP2 = N3.frac (22777871250996427320591542236079090161) (5529650859169664368271655425450749591057230321) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP1 = N3.frac (4772616813761233369) (74361622219863280550361) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5529650859169664368271655425450749591057230321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4772616813761233369 : Int) * (4772616813761233369 : Int) * (5529650859169664368271655425450749591057230321 : Int) = (22777871250996427320591542236079090161 : Int) * 74361622219863280550361 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP1 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (22777871250996427320591542236079090161) (5529650859169664368271655425450749591057230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5529650859169664368271655425450749591057230321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5529650859169664368271655425450749591057230321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22777871250996427320591542236079090161 : Int) * 5529650859169664368271655425450749591057230321 = (22777871250996427320591542236079090161 : Int) * 5529650859169664368271655425450749591057230321 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP1 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 1 q11EdgeS002G012082P06LogP1 q11EdgeS002G012082P06LogP2 q11EdgeS002G012082P06LogP1_exact hBridge19
theorem q11EdgeS002G012082P06LogP3_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P06LogP3 := by
  have hBridge1 : q11EdgeS002G012082P06LogP3 = N3.frac (108710051314194167704231990557728223669407756046712782409) (411193808197316993815450295072427564962606176652141983774361216695881) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP2 = N3.frac (22777871250996427320591542236079090161) (5529650859169664368271655425450749591057230321) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (5529650859169664368271655425450749591057230321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411193808197316993815450295072427564962606176652141983774361216695881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22777871250996427320591542236079090161 : Int) * (4772616813761233369 : Int) * (411193808197316993815450295072427564962606176652141983774361216695881 : Int) = (108710051314194167704231990557728223669407756046712782409 : Int) * 5529650859169664368271655425450749591057230321 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP2 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (108710051314194167704231990557728223669407756046712782409) (411193808197316993815450295072427564962606176652141983774361216695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411193808197316993815450295072427564962606176652141983774361216695881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411193808197316993815450295072427564962606176652141983774361216695881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108710051314194167704231990557728223669407756046712782409 : Int) * 411193808197316993815450295072427564962606176652141983774361216695881 = (108710051314194167704231990557728223669407756046712782409 : Int) * 411193808197316993815450295072427564962606176652141983774361216695881 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP2 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 2 q11EdgeS002G012082P06LogP2 q11EdgeS002G012082P06LogP3 q11EdgeS002G012082P06LogP2_exact hBridge19
theorem q11EdgeS002G012082P06LogP4_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P06LogP4 := by
  have hBridge1 : q11EdgeS002G012082P06LogP4 = N3.frac (518831418726969548937826113189914481099075654951392647077373335245567005921) (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP3 = N3.frac (108710051314194167704231990557728223669407756046712782409) (411193808197316993815450295072427564962606176652141983774361216695881) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (411193808197316993815450295072427564962606176652141983774361216695881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108710051314194167704231990557728223669407756046712782409 : Int) * (4772616813761233369 : Int) * (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 : Int) = (518831418726969548937826113189914481099075654951392647077373335245567005921 : Int) * 411193808197316993815450295072427564962606176652141983774361216695881 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP3 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (518831418726969548937826113189914481099075654951392647077373335245567005921) (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518831418726969548937826113189914481099075654951392647077373335245567005921 : Int) * 30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 = (518831418726969548937826113189914481099075654951392647077373335245567005921 : Int) * 30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP3 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 3 q11EdgeS002G012082P06LogP3 q11EdgeS002G012082P06LogP4 q11EdgeS002G012082P06LogP3_exact hBridge19
theorem q11EdgeS002G012082P06LogP5_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P06LogP5 := by
  have hBridge1 : q11EdgeS002G012082P06LogP5 = N3.frac (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849) (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP4 = N3.frac (518831418726969548937826113189914481099075654951392647077373335245567005921) (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518831418726969548937826113189914481099075654951392647077373335245567005921 : Int) * (4772616813761233369 : Int) * (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 : Int) = (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849 : Int) * 30577038624315807320538889535252515792986566484519786115143435654186543218570372731641763041 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP4 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849) (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849 : Int) * 2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 = (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849 : Int) * 2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP4 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 4 q11EdgeS002G012082P06LogP4 q11EdgeS002G012082P06LogP5 q11EdgeS002G012082P06LogP4_exact hBridge19
theorem q11EdgeS002G012082P06LogP6_exact : (q11EdgeS002G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P06LogP6 := by
  have hBridge1 : q11EdgeS002G012082P06LogP6 = N3.frac (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281) (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161) := rfl
  have hBridge2 : q11EdgeS002G012082P06LogP5 = N3.frac (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849) (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801) := rfl
  have hBridge3 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hInt4 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge8 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge10 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge9.trans hBridge8
  have hInt11 : (2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2476183552523929714620275920378978658205353126848939428810577447647415483836384564005485777849 : Int) * (4772616813761233369 : Int) * (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 : Int) = (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281 : Int) * 2273758194783540094051916447578966907464494842008666534183613755058629883820848951439851394585339216136126829007801 * 74361622219863280550361 := rfl
  have hBridge15 : (q11EdgeS002G012082P06LogP5 * (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281) (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281 : Int) * 169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 = (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281 : Int) * 169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 := rfl
  have hBridge19 : (q11EdgeS002G012082P06LogP5 * (q11EdgeS002G012082P06LogY ^ 2)) = q11EdgeS002G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06LogY ^ 2) 5 q11EdgeS002G012082P06LogP5 q11EdgeS002G012082P06LogP6 q11EdgeS002G012082P06LogP5_exact hBridge19
def q11EdgeS002G012082P06LogPositive : QI := ⟨((372252968979 : Rat) / 549755813888), ((93063242245 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P06LogPositive_exact : logPos q11EdgeS002G012082P06LogArgument q11EdgeS002G012082P06LogK = q11EdgeS002G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P06LogArgument q11EdgeS002G012082P06LogK q11EdgeS002G012082P06LogDown q11EdgeS002G012082P06LogUp q11EdgeS002G012082P06LogY q11EdgeS002G012082P06LogH0 q11EdgeS002G012082P06LogP6 q11EdgeS002G012082P06LogPositive
    q11EdgeS002G012082P06LogDown_exact q11EdgeS002G012082P06LogUp_exact q11EdgeS002G012082P06LogY_exact q11EdgeS002G012082P06LogH0_exact q11EdgeS002G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06LogDown = N3.frac (135254321509) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G012082P06LogUp = N3.frac (1082034572073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P06LogY = N3.frac (-2184631963) (272693274981) := rfl
  have hBridge7 : q11EdgeS002G012082P06LogH0 = N3.frac (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924) (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795) := rfl
  have hBridge8 : q11EdgeS002G012082P06LogP6 = N3.frac (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281) (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135254321509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135254321508 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (272693274981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272693274980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2184631963 : Int) * 1 < (0 : Int) * 272693274981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184631962 rfl
  have hBridge16 : q11EdgeS002G012082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P06LogY) = N3.frac (2184631963) (272693274981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2184631963) (272693274981))
  have hInt18 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2184631963 : Int) * (291805211238532578392016815265424880023176316353575950157450398357046826826769831099476444568238138108657156293693924 : Int) * (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) = (-637486991441665087972003078662313521674071161490621630062061022837887184173487237064027673369370771107780790647890361709292812 : Int) * 272693274981 * 291798968330554312069995944105967419791276838057778871886897098565857501757008948768114262305118532737469609722667795 := rfl
  have hBridge22 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0) = N3.frac (-637486991441665087972003078662313521674071161490621630062061022837887184173487237064027673369370771107780790647890361709292812) (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-637486991441665087972003078662313521674071161490621630062061022837887184173487237064027673369370771107780790647890361709292812 : Int) * (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) = (-1274973982883330175944006157324627043348142322981243260124122045675774368346974474128055346738741542215561581295780723418585624 : Int) * 1 * 79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) = N3.frac (-1274973982883330175944006157324627043348142322981243260124122045675774368346974474128055346738741542215561581295780723418585624) (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46107073803726556696810268345732720529121042433249847709493153765262467454423497416916487782572114860982449604686531462771568117657029484642262317941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2184631963 : Int) * (11817875256734729088777200238079364070498714420566130483745881034351093967462121924209792114032012448390579843281 : Int) * (46107073803726556696810268345732720529121042433249847709493153765262467454423497416916487782572114860982449604686531462771568117657029484642262317941 : Int) = (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 272693274981 * 169080347899811916179108908179476702476550255155006307205186023022243588118724693856759969477980541621585937150436380466771171186842366161 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) = N3.frac (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603) (46107073803726556696810268345732720529121042433249847709493153765262467454423497416916487782572114860982449604686531462771568117657029484642262317941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (272693274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2184631963 : Int) * (-2184631963 : Int) * (74361622219863280550361 : Int) = (4772616813761233369 : Int) * 272693274981 * 272693274981 := rfl
  have hBridge37 : (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) = N3.frac (4772616813761233369) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P06LogY ^ 2) = (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogY) := pow_two q11EdgeS002G012082P06LogY
  have hBridge39 : (q11EdgeS002G012082P06LogY ^ 2) = N3.frac (4772616813761233369) (74361622219863280550361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74361622219863280550361 - (4772616813761233369 : Int) * 1) * (74361622219863280550361 : Int) = (74356849603049519316992 : Int) * 1 * 74361622219863280550361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2)) = N3.frac (74356849603049519316992) (74361622219863280550361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (46107073803726556696810268345732720529121042433249847709493153765262467454423497416916487782572114860982449604686531462771568117657029484642262317941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74361622219863280550361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (46104114597228635300996535372983701548379386380943581913202662116532817048200325377632491562419197705456243417235148600002624144917830666723631562752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74356849603049519316992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 74361622219863280550361 * (46104114597228635300996535372983701548379386380943581913202662116532817048200325377632491562419197705456243417235148600002624144917830666723631562752 : Int) = (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 46107073803726556696810268345732720529121042433249847709493153765262467454423497416916487782572114860982449604686531462771568117657029484642262317941 * (74356849603049519316992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))) = N3.frac (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603) (46104114597228635300996535372983701548379386380943581913202662116532817048200325377632491562419197705456243417235148600002624144917830666723631562752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (46104114597228635300996535372983701548379386380943581913202662116532817048200325377632491562419197705456243417235148600002624144917830666723631562752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * (23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 : Int) = (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 1 * 46104114597228635300996535372983701548379386380943581913202662116532817048200325377632491562419197705456243417235148600002624144917830666723631562752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2)))) = N3.frac (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603) (23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G012082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G012082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1082034572073 : Int) * 137438953472 - (135254321509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082034572072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135254321509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1082034572072 : Int) = (1 : Int) * 1099511627776 * (135254321509 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) / q11EdgeS002G012082P06LogDown) = N3.frac (1) (1082034572072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1274973982883330175944006157324627043348142322981243260124122045675774368346974474128055346738741542215561581295780723418585624 : Int) * 23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 - (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895) * (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) = (-142204573039585221043912430137760218360742276565931079018933748704529498008326114157594518307488477048969611944880552091837642691411716925182030566667 : Int) * 79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 * 23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) = N3.frac (-142204573039585221043912430137760218360742276565931079018933748704529498008326114157594518307488477048969611944880552091837642691411716925182030566667) (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-142204573039585221043912430137760218360742276565931079018933748704529498008326114157594518307488477048969611944880552091837642691411716925182030566667 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) * (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Int) = (573111134355271515210510139930331977724247360549522769641202079478299172181962860955127688272983602547691677338262945446817817353522495555625020791028980796364031717 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogK : Rat) * L2.lo)) = N3.frac (573111134355271515210510139930331977724247360549522769641202079478299172181962860955127688272983602547691677338262945446817817353522495555625020791028980796364031717) (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1274973982883330175944006157324627043348142322981243260124122045675774368346974474128055346738741542215561581295780723418585624 : Int) * 23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 + (25817708020609520179488536225759388479125276873577793210019903677238900845334233547431775369899675199967948633735203390603 : Int) * 79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895) * (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) = (-142204573039585221043912410258125042491411738359758185184204619778066305353425342442268686833534826141609780422413517269087738716091268949075419802357 : Int) * 79571616310135957525458691305643279808169716425586099877545600830070440464685731910501123735597650971578050966234200170847936895 * 23052057298614317650498267686491850774189693190471790956601331058266408524100162688816245781209598852728121708617574300001312072458915333361815781376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) = N3.frac (-142204573039585221043912410258125042491411738359758185184204619778066305353425342442268686833534826141609780422413517269087738716091268949075419802357) (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082034572072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-142204573039585221043912410258125042491411738359758185184204619778066305353425342442268686833534826141609780422413517269087738716091268949075419802357 : Int) * 1082034572072 + (1 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) * (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) = (-142204573031383041290106951116873278494051000111319799128232948179516354305893590558137320558172603931634390135917108763214208555839040911801096940277 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 * 1082034572072 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) / q11EdgeS002G012082P06LogDown)) = N3.frac (-142204573031383041290106951116873278494051000111319799128232948179516354305893590558137320558172603931634390135917108763214208555839040911801096940277) (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-142204573031383041290106951116873278494051000111319799128232948179516354305893590558137320558172603931634390135917108763214208555839040911801096940277 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760) * (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Int) = (573111134356053736028331692310021523561853133475272609656495566302653800098367969984600970613137719726849838161582298444304290531755684386847692182924912269461289243 : Int) * 8875042059966512295441833059299362548063031878331639518291512457432567281778562635194254625765695558300326857817766105500505147896682403344299075829760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) / q11EdgeS002G012082P06LogDown)) + ((q11EdgeS002G012082P06LogK : Rat) * L2.hi)) = N3.frac (573111134356053736028331692310021523561853133475272609656495566302653800098367969984600970613137719726849838161582298444304290531755684386847692182924912269461289243) (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744505937958 : Int) * 846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 ≤ (573111134355271515210510139930331977724247360549522769641202079478299172181962860955127688272983602547691677338262945446817817353522495555625020791028980796364031717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581352788448622527801919932819495279874562365611700878933714508678405636998274442503149396598577609067855876842795101844894599820955333765108405400461295416762171392 rfl
  have hInt115 : (573111134355271515210510139930331977724247360549522769641202079478299172181962860955127688272983602547691677338262945446817817353522495555625020791028980796364031717 : Int) * 1099511627776 < ((744505937958 : Int)+1) * 846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265037178512905515510327635244179889885477143048771945000031109896935328442338601777308541191882553886505739083734411085069956672487430836055370599538704583237828607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogK : Rat) * L2.lo))) = N3.frac (744505937958) 1099511627776 := root129_rdn_cert (744505937958 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744505937960 : Int)-1) * 846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 < (573111134356053736028331692310021523561853133475272609656495566302653800098367969984600970613137719726849838161582298444304290531755684386847692182924912269461289243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595023706170343491777371310191908854280359437538150487616934831148457354796585623947179365172552274315748414665762549655467666852334923582587858177376470190488813567 rfl
  have hInt119 : (573111134356053736028331692310021523561853133475272609656495566302653800098367969984600970613137719726849838161582298444304290531755684386847692182924912269461289243 : Int) * 1099511627776 ≤ (744505937960 : Int) * 846389966961528043312247568063675169760039508660472823933745618575340965440613044280457937790460162954361615926529512929964556493442764601163776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251366260791184551534876257871766315479680071122322336316810787426883610644027420333278572617907888638613201260766963274496889641107841018575917822623529809511186432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) / q11EdgeS002G012082P06LogDown)) + ((q11EdgeS002G012082P06LogK : Rat) * L2.hi))) = N3.frac (744505937960) 1099511627776 := root129_rup_cert (744505937960 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P06LogPositive.lo = N3.frac (372252968979) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G012082P06LogPositive.hi = N3.frac (93063242245) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744505937958 : Int) * 549755813888 = (372252968979 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogK : Rat) * L2.lo))) = q11EdgeS002G012082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744505937960 : Int) * 137438953472 = (93063242245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P06LogY * q11EdgeS002G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P06LogY) * q11EdgeS002G012082P06LogP6) / ((1 : Rat) - (q11EdgeS002G012082P06LogY ^ 2))))) + ((q11EdgeS002G012082P06LogUp - q11EdgeS002G012082P06LogDown) / q11EdgeS002G012082P06LogDown)) + ((q11EdgeS002G012082P06LogK : Rat) * L2.hi))) = q11EdgeS002G012082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P06LogValue : QI := ⟨((372252968979 : Rat) / 549755813888), ((93063242245 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P06LogValue_exact : logI q11EdgeS002G012082P06LogArgument = q11EdgeS002G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P06LogArgument q11EdgeS002G012082P06LogK q11EdgeS002G012082P06LogPositive q11EdgeS002G012082P06LogValue q11EdgeS002G012082P06LogK_exact q11EdgeS002G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06LogArgument = N3.frac (3106468679928867907656867375511109078154001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (3106468679928867907656867375511109078154001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3106468679928867907656867375511109078154000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P06LogPositive.lo = N3.frac (372252968979) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082P06LogPositive.hi = N3.frac (93063242245) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G012082P06LogValue.lo = N3.frac (372252968979) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082P06LogValue.hi = N3.frac (93063242245) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372252968979 : Int) * 549755813888 = (372252968979 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082P06LogPositive.lo = q11EdgeS002G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93063242245 : Int) * 137438953472 = (93063242245 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G012082P06LogPositive.hi = q11EdgeS002G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P06AtanMagnitude : Rat := ((1750738844690074577001 : Rat) / 203426098675000000000)
def q11EdgeS002G012082P06AtanReduced : Rat := ((203426098675000000000 : Rat) / 1750738844690074577001)
def q11EdgeS002G012082P06AtanRatio : Rat := ((203426098675000000000 : Rat) / 1750738844690074577001)
def q11EdgeS002G012082P06AtanDown : Rat := ((127757124693 : Rat) / 1099511627776)
def q11EdgeS002G012082P06AtanUp : Rat := ((63878562347 : Rat) / 549755813888)
def q11EdgeS002G012082P06AtanIndex : Nat := 0
theorem q11EdgeS002G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P06AtanArgument = q11EdgeS002G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P06AtanArgument = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (1750738844690074577001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750738844690074577001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P06AtanMagnitude = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1750738844690074577001 : Int) * 203426098675000000000 = (1750738844690074577001 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082P06AtanArgument = q11EdgeS002G012082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P06AtanMagnitude = q11EdgeS002G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P06AtanMagnitude = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (1750738844690074577001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547312746015074577000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (1750738844690074577001 : Int) = (203426098675000000000 : Int) * 1 * (1750738844690074577001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P06AtanMagnitude) = N3.frac (203426098675000000000) (1750738844690074577001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P06AtanReduced = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hInt14 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 1750738844690074577001 = (203426098675000000000 : Int) * 1750738844690074577001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P06AtanMagnitude) = q11EdgeS002G012082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P06AtanIndex_exact : atIdx q11EdgeS002G012082P06AtanReduced = q11EdgeS002G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P06AtanReduced = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1750738844690074577001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750738844690074577000 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 1750738844690074577001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123330055290074577000 rfl
  have hBridge13 : q11EdgeS002G012082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P06AtanIndex]
theorem q11EdgeS002G012082P06AtanRatio_exact : (q11EdgeS002G012082P06AtanReduced - (q11EdgeS002G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P06AtanReduced * ((q11EdgeS002G012082P06AtanIndex : Rat) / 4)) = q11EdgeS002G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P06AtanReduced = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 1750738844690074577001) * (1750738844690074577001 : Int) = (203426098675000000000 : Int) * 1750738844690074577001 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P06AtanReduced - ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (1750738844690074577001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1750738844690074577001 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P06AtanReduced * ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P06AtanReduced * ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (1750738844690074577001 : Int) = (203426098675000000000 : Int) * 1750738844690074577001 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P06AtanReduced - ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P06AtanReduced * ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (1750738844690074577001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P06AtanRatio = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hInt35 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1750738844690074577001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 1750738844690074577001 = (203426098675000000000 : Int) * 1750738844690074577001 := rfl
  have hBridge38 : ((q11EdgeS002G012082P06AtanReduced - ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P06AtanReduced * ((q11EdgeS002G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P06AtanDown_exact : rdn q11EdgeS002G012082P06AtanRatio = q11EdgeS002G012082P06AtanDown := by
  have hBridge1 : q11EdgeS002G012082P06AtanRatio = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hInt2 : 0 < (1750738844690074577001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127757124693 : Int) * 1750738844690074577001 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321828123414013014307 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((127757124693 : Int)+1) * 1750738844690074577001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428910721276061562693 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P06AtanRatio) = N3.frac (127757124693) 1099511627776 := root129_rdn_cert (127757124693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127757124693 : Int) * 1099511627776 = (127757124693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P06AtanRatio) = q11EdgeS002G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P06AtanUp_exact : rup q11EdgeS002G012082P06AtanRatio = q11EdgeS002G012082P06AtanUp := by
  have hBridge1 : q11EdgeS002G012082P06AtanRatio = N3.frac (203426098675000000000) (1750738844690074577001) := rfl
  have hInt2 : 0 < (1750738844690074577001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127757124694 : Int)-1) * 1750738844690074577001 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321828123414013014306 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (127757124694 : Int) * 1750738844690074577001 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428910721276061562694 rfl
  have hBridge5 : (rup q11EdgeS002G012082P06AtanRatio) = N3.frac (127757124694) 1099511627776 := root129_rup_cert (127757124694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P06AtanUp = N3.frac (63878562347) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127757124694 : Int) * 549755813888 = (63878562347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P06AtanRatio) = q11EdgeS002G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P06AtanH0 : Rat := ((89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G012082P06AtanH1 : Rat := ((74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G012082P06AtanH2 : Rat := ((12249895790546051105465629931114870644691251582617160031751106871310441487 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G012082P06AtanH3 : Rat := ((1446324098203214029305973621976439645355252069861 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G012082P06AtanH4 : Rat := ((1195571551779319651697245 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P06AtanP1 : Rat := ((16321882909822750344249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082P06AtanP2 : Rat := ((266403861721963971846020157209643848007374001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082P06AtanP3 : Rat := ((4348212637750506930928322435390267481133378988103600901013242470249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082P06AtanP4 : Rat := ((70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082P06AtanP5 : Rat := ((1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082P06AtanP6 : Rat := ((18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082P06AtanH6_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 6 0 = q11EdgeS002G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P06AtanH5_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 5 1 = q11EdgeS002G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16321882909822750344249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH6)) = q11EdgeS002G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 5 0 q11EdgeS002G012082P06AtanH6 q11EdgeS002G012082P06AtanH5 q11EdgeS002G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e207fc3bdcf5e5d : q11EdgeS002G012082P06AtanH4 = N3.frac (1195571551779319651697245) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanH4_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 4 2 = q11EdgeS002G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH4 = N3.frac (1195571551779319651697245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e207fc3bdcf5e5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-16321882909822750344249 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1483807537256613667659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH5) = N3.frac (-1483807537256613667659) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1483807537256613667659 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1195571551779319651697245 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH5)) = N3.frac (1195571551779319651697245) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1195571551779319651697245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1195571551779319651697245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH5)) = q11EdgeS002G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 4 1 q11EdgeS002G012082P06AtanH5 q11EdgeS002G012082P06AtanH4 q11EdgeS002G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f82f726cfda165a : q11EdgeS002G012082P06AtanH3 = N3.frac (1446324098203214029305973621976439645355252069861) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanH3_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 3 3 = q11EdgeS002G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH3 = N3.frac (1446324098203214029305973621976439645355252069861) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f82f726cfda165a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH4 = N3.frac (1195571551779319651697245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e207fc3bdcf5e5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-16321882909822750344249 : Int) * (1195571551779319651697245 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-2168219875384126985387315819977624900097210445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH4) = N3.frac (-2168219875384126985387315819977624900097210445) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-2168219875384126985387315819977624900097210445 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1446324098203214029305973621976439645355252069861 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH4)) = N3.frac (1446324098203214029305973621976439645355252069861) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1446324098203214029305973621976439645355252069861 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1446324098203214029305973621976439645355252069861 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH4)) = q11EdgeS002G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 3 2 q11EdgeS002G012082P06AtanH4 q11EdgeS002G012082P06AtanH3 q11EdgeS002G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e90b4be120205a57 : q11EdgeS002G012082P06AtanH2 = N3.frac (12249895790546051105465629931114870644691251582617160031751106871310441487) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanH2_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 2 4 = q11EdgeS002G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH2 = N3.frac (12249895790546051105465629931114870644691251582617160031751106871310441487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90b4be120205a57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH3 = N3.frac (1446324098203214029305973621976439645355252069861) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f82f726cfda165a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-16321882909822750344249 : Int) * (1446324098203214029305973621976439645355252069861 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-23606732580527840323490514817111793220227139102434535020027307547579389 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH3) = N3.frac (-23606732580527840323490514817111793220227139102434535020027307547579389) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-23606732580527840323490514817111793220227139102434535020027307547579389 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12249895790546051105465629931114870644691251582617160031751106871310441487 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH3)) = N3.frac (12249895790546051105465629931114870644691251582617160031751106871310441487) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12249895790546051105465629931114870644691251582617160031751106871310441487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12249895790546051105465629931114870644691251582617160031751106871310441487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH3)) = q11EdgeS002G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 2 3 q11EdgeS002G012082P06AtanH3 q11EdgeS002G012082P06AtanH2 q11EdgeS002G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75ff9bed72d0224c : q11EdgeS002G012082P06AtanH1 = N3.frac (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanH1_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 1 5 = q11EdgeS002G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH1 = N3.frac (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75ff9bed72d0224c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH2 = N3.frac (12249895790546051105465629931114870644691251582617160031751106871310441487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90b4be120205a57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-16321882909822750344249 : Int) * (12249895790546051105465629931114870644691251582617160031751106871310441487 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-199941364750823241294426161206292048522594348767421057616273223065172304288567300758177421458263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH2) = N3.frac (-199941364750823241294426161206292048522594348767421057616273223065172304288567300758177421458263) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-199941364750823241294426161206292048522594348767421057616273223065172304288567300758177421458263 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH2)) = N3.frac (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH2)) = q11EdgeS002G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 1 4 q11EdgeS002G012082P06AtanH2 q11EdgeS002G012082P06AtanH1 q11EdgeS002G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1aca450e980087ad : q11EdgeS002G012082P06AtanH0 = N3.frac (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanH0_exact : hsum (-q11EdgeS002G012082P06AtanDown ^ 2) 0 6 = q11EdgeS002G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge8 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (-16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P06AtanH0 = N3.frac (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aca450e980087ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P06AtanH1 = N3.frac (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75ff9bed72d0224c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-16321882909822750344249 : Int) * (74159722162979383159942481232315447865526875236180583775297636604582173489456717348529140778405371 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-403475433923045547818876360075705038957983463890771352540000679921826161047497524438486911643332474095981813938506853793 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH1) = N3.frac (-403475433923045547818876360075705038957983463890771352540000679921826161047497524438486911643332474095981813938506853793) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-403475433923045547818876360075705038957983463890771352540000679921826161047497524438486911643332474095981813938506853793 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH1)) = N3.frac (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P06AtanDown ^ 2)) * q11EdgeS002G012082P06AtanH1)) = q11EdgeS002G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P06AtanDown ^ 2) 0 5 q11EdgeS002G012082P06AtanH1 q11EdgeS002G012082P06AtanH0 q11EdgeS002G012082P06AtanH1_exact hBridge33
theorem q11EdgeS002G012082P06AtanP0_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0f6f3370ec37211 : q11EdgeS002G012082P06AtanP1 = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP1_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP1 = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0f6f3370ec37211
  have hBridge2 : q11EdgeS002G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP0 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16321882909822750344249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16321882909822750344249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP0 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 0 q11EdgeS002G012082P06AtanP0 q11EdgeS002G012082P06AtanP1 q11EdgeS002G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1b439e411b09674 : q11EdgeS002G012082P06AtanP2 = N3.frac (266403861721963971846020157209643848007374001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP2_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP2 = N3.frac (266403861721963971846020157209643848007374001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1b439e411b09674
  have hBridge2 : q11EdgeS002G012082P06AtanP1 = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0f6f3370ec37211
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16321882909822750344249 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (266403861721963971846020157209643848007374001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP1 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (266403861721963971846020157209643848007374001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266403861721963971846020157209643848007374001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (266403861721963971846020157209643848007374001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP1 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 1 q11EdgeS002G012082P06AtanP1 q11EdgeS002G012082P06AtanP2 q11EdgeS002G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f24be2288b4caf5e : q11EdgeS002G012082P06AtanP3 = N3.frac (4348212637750506930928322435390267481133378988103600901013242470249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP3_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP3 = N3.frac (4348212637750506930928322435390267481133378988103600901013242470249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f24be2288b4caf5e
  have hBridge2 : q11EdgeS002G012082P06AtanP2 = N3.frac (266403861721963971846020157209643848007374001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1b439e411b09674
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266403861721963971846020157209643848007374001 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4348212637750506930928322435390267481133378988103600901013242470249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP2 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (4348212637750506930928322435390267481133378988103600901013242470249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4348212637750506930928322435390267481133378988103600901013242470249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4348212637750506930928322435390267481133378988103600901013242470249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP2 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 2 q11EdgeS002G012082P06AtanP2 q11EdgeS002G012082P06AtanP3 q11EdgeS002G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9e2fd8c9b8e91a8 : q11EdgeS002G012082P06AtanP4 = N3.frac (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP4_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP4 = N3.frac (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e2fd8c9b8e91a8
  have hBridge2 : q11EdgeS002G012082P06AtanP3 = N3.frac (4348212637750506930928322435390267481133378988103600901013242470249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f24be2288b4caf5e
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4348212637750506930928322435390267481133378988103600901013242470249 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP3 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP3 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 3 q11EdgeS002G012082P06AtanP3 q11EdgeS002G012082P06AtanP4 q11EdgeS002G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_317cbc4e2d05b07b : q11EdgeS002G012082P06AtanP5 = N3.frac (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP5_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP5 = N3.frac (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_317cbc4e2d05b07b
  have hBridge2 : q11EdgeS002G012082P06AtanP4 = N3.frac (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e2fd8c9b8e91a8
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70971017540375300726582111372633201294110791086114555542751863974815245889646071890748001 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP4 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP4 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 4 q11EdgeS002G012082P06AtanP4 q11EdgeS002G012082P06AtanP5 q11EdgeS002G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_693065fc57e80ad4 : q11EdgeS002G012082P06AtanP6 = N3.frac (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanP6_exact : (q11EdgeS002G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P06AtanP6 = N3.frac (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_693065fc57e80ad4
  have hBridge2 : q11EdgeS002G012082P06AtanP5 = N3.frac (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_317cbc4e2d05b07b
  have hBridge3 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127757124693 : Int) * (127757124693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16321882909822750344249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P06AtanDown ^ 2) = (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanDown) := pow_two q11EdgeS002G012082P06AtanDown
  have hBridge10 : (q11EdgeS002G012082P06AtanDown ^ 2) = N3.frac (16321882909822750344249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1158380638284982267487981441527568710485302827663259276991819338615078495440912385874465000660698429140858596249 : Int) * (16321882909822750344249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P06AtanP5 * (q11EdgeS002G012082P06AtanDown ^ 2)) = N3.frac (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P06AtanP5 * (q11EdgeS002G012082P06AtanDown ^ 2)) = q11EdgeS002G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P06AtanDown ^ 2) 5 q11EdgeS002G012082P06AtanP5 q11EdgeS002G012082P06AtanP6 q11EdgeS002G012082P06AtanP5_exact hBridge19
def q11EdgeS002G012082P06AtanSeries : QI := ⟨((180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Rat) / (455 * 2 ^ 520)), ((180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G012082P06AtanShifted : QI := ⟨((180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Rat) / (455 * 2 ^ 520)), ((180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G012082P06AtanPositive : QI := ⟨((43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Rat) / (8678436279296875 * 2 ^ 520)), ((43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G012082P06AtanValue : QI := ⟨((1599922044223 : Rat) / 1099511627776), ((1599922044225 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d25847a931b03dc2 : q11EdgeS002G012082P06AtanSeries.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfe29f029d4579e6 : q11EdgeS002G012082P06AtanSeries.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanSeries_exact : atser q11EdgeS002G012082P06AtanRatio = q11EdgeS002G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P06AtanRatio q11EdgeS002G012082P06AtanDown q11EdgeS002G012082P06AtanUp q11EdgeS002G012082P06AtanH0 q11EdgeS002G012082P06AtanP6 q11EdgeS002G012082P06AtanSeries
    q11EdgeS002G012082P06AtanDown_exact q11EdgeS002G012082P06AtanUp_exact q11EdgeS002G012082P06AtanH0_exact q11EdgeS002G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06AtanDown = N3.frac (127757124693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P06AtanUp = N3.frac (63878562347) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082P06AtanH0 = N3.frac (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aca450e980087ad
  have hBridge7 : q11EdgeS002G012082P06AtanP6 = N3.frac (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_693065fc57e80ad4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (127757124693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127757124693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (127757124693 : Int) * (89975270299118755090138294660029710562581719285132051596533076799000840609541944287599100453161491626160629205107655414367 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (11494981826890894202065726565495791775428451890712938336789186019108895691565068301964457330189185491749278846204276205262161402664331 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) = N3.frac (11494981826890894202065726565495791775428451890712938336789186019108895691565068301964457330189185491749278846204276205262161402664331) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (127757124693 : Int) * (18906953143093221212000496162920603919480163739502107917683432686151495630432833621397010956319391402789619120722699551716295650122001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) = N3.frac (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat)) = N3.frac (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((11494981826890894202065726565495791775428451890712938336789186019108895691565068301964457330189185491749278846204276205262161402664331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) - ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat))) = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((11494981826890894202065726565495791775428451890712938336789186019108895691565068301964457330189185491749278846204276205262161402664331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2415497970266868934104579976264115637999891810607627970975824889384928561545652170530140681603983663780065558052146946904193985532689982419670693 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (180655544244965984404147660668586563387372737652599892106866728024000606788279760168774792234728701938549230669415915020342541479150533269619927431630936381583 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) + ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat))) = N3.frac (180655544244965984404147660668586563387372737652599892106866728024000606788279760168774792234728701938549230669415915020342541479150533269619927431630936381583) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63878562347 : Int) * 1099511627776 - (127757124693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082P06AtanUp - q11EdgeS002G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((180655544244965984404147660668586563387372737652599892106866728024000606788279760168774792234728701938549230669415915020342541479150533269619927431630936381583 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) + ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P06AtanUp - q11EdgeS002G012082P06AtanDown)) = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P06AtanSeries.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d25847a931b03dc2
  have hBridge52 : q11EdgeS002G012082P06AtanSeries.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfe29f029d4579e6
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) - ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat))) = q11EdgeS002G012082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanH0) + ((q11EdgeS002G012082P06AtanDown * q11EdgeS002G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P06AtanUp - q11EdgeS002G012082P06AtanDown)) = q11EdgeS002G012082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b8bf6e63ad55331 : q11EdgeS002G012082P06AtanShifted.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_006af9be6e97e474 : q11EdgeS002G012082P06AtanShifted.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanShifted_exact : atanS q11EdgeS002G012082P06AtanReduced = q11EdgeS002G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P06AtanReduced q11EdgeS002G012082P06AtanRatio q11EdgeS002G012082P06AtanIndex q11EdgeS002G012082P06AtanSeries q11EdgeS002G012082P06AtanShifted
    q11EdgeS002G012082P06AtanIndex_exact q11EdgeS002G012082P06AtanRatio_exact q11EdgeS002G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06AtanSeries.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d25847a931b03dc2
  have hBridge5 : q11EdgeS002G012082P06AtanSeries.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfe29f029d4579e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P06AtanSeries.lo) = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P06AtanSeries.hi) = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P06AtanShifted.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8bf6e63ad55331
  have hBridge17 : q11EdgeS002G012082P06AtanShifted.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_006af9be6e97e474
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P06AtanSeries.lo) = q11EdgeS002G012082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P06AtanSeries.hi) = q11EdgeS002G012082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_47626ff4e8d67327 : q11EdgeS002G012082P06AtanPositive.lo = N3.frac (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_febec1725bea9dc2 : q11EdgeS002G012082P06AtanPositive.hi = N3.frac (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P06AtanPositive_exact : atanP q11EdgeS002G012082P06AtanMagnitude = q11EdgeS002G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P06AtanMagnitude q11EdgeS002G012082P06AtanReduced q11EdgeS002G012082P06AtanShifted q11EdgeS002G012082P06AtanPositive
    q11EdgeS002G012082P06AtanReduced_exact q11EdgeS002G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06AtanMagnitude = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (1750738844690074577001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547312746015074577000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P06AtanShifted.lo = N3.frac (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8bf6e63ad55331
  have hBridge24 : q11EdgeS002G012082P06AtanShifted.hi = N3.frac (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_006af9be6e97e474
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (180655544246386379994541437133865190126928628321715504261779289897641523204909304309937785591883441215443119516293636274002781492567962098554003601445298411663 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P06AtanShifted.hi) = N3.frac (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (180655544244796899546228979843199242789034249557939899680124194066032299046022815169466596582791592090836951812951310431278891192867239690632639132861559433073 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P06AtanShifted.lo) = N3.frac (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P06AtanPositive.lo = N3.frac (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47626ff4e8d67327
  have hBridge46 : q11EdgeS002G012082P06AtanPositive.hi = N3.frac (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_febec1725bea9dc2
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P06AtanShifted.hi) = q11EdgeS002G012082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P06AtanShifted.lo) = q11EdgeS002G012082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P06AtanValue_exact : atanI q11EdgeS002G012082P06AtanArgument = q11EdgeS002G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P06AtanArgument q11EdgeS002G012082P06AtanMagnitude q11EdgeS002G012082P06AtanPositive q11EdgeS002G012082P06AtanValue
    q11EdgeS002G012082P06AtanMagnitude_exact q11EdgeS002G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06AtanArgument = N3.frac (1750738844690074577001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (1750738844690074577001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750738844690074577001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P06AtanPositive.lo = N3.frac (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47626ff4e8d67327
  have hBridge10 : q11EdgeS002G012082P06AtanPositive.hi = N3.frac (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_febec1725bea9dc2
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1599922044223 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 688905172856467675165680021047468206846547803358984979304503099055772540606559199171169431716565472174462569669203703994928712323444224038294184304231702627401502522605568 rfl
  have hInt13 : (43344921428454946011046930417739642114575017142857446247008591990974532474821795082896333777024454081062561105065813560123006210044863184337258790048810572373236344449312493 : Int) * 1099511627776 < ((1599922044223 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29098949358998423341954346220083684078324894815632904604993448350619045006675979250266588408449162357898606255891592942188948322244112852746995416759089897372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P06AtanPositive.lo) = N3.frac (1599922044223) 1099511627776 := root129_rdn_cert (1599922044223 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1599922044225 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4234871816155703099764730029818639733540211843495545835705793726819642575569258414125465824824656730280674201566448102850906252411721411866250756200576855210893466849509375 rfl
  have hInt17 : (43344921428485262944795579340260556495386446947139266341428053784597927136955444743489266370946242923910300883481392982101204544813321205194852149613275459246992809544472851 : Int) * 1099511627776 ≤ (1599922044225 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25552982715699187917355296211312512551631230775496343748592157722855174971713280035312292015341071099792394623994348543332970782155835664919038844862744744789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G012082P06AtanPositive.hi) = N3.frac (1599922044225) 1099511627776 := root129_rup_cert (1599922044225 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P06AtanValue.lo = N3.frac (1599922044223) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P06AtanValue.hi = N3.frac (1599922044225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599922044223 : Int) * 1099511627776 = (1599922044223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P06AtanPositive.lo) = q11EdgeS002G012082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599922044225 : Int) * 1099511627776 = (1599922044225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P06AtanPositive.hi) = q11EdgeS002G012082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P06 : EV := ⟨⟨((-188602307313 : Rat) / 274877906944), ((-754409229249 : Rat) / 1099511627776)⟩, ⟨((372252968979 : Rat) / 1099511627776), ((93063242245 : Rat) / 274877906944)⟩, ⟨((1599922044223 : Rat) / 1099511627776), ((1599922044225 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P06AtU_exact : edge q11EdgeS002G012082P06U q11EdgeS002G012082Y = q11EdgeS002G012082P06 := by
  refine q11Edge082_exact q11EdgeS002G012082P06U q11EdgeS002G012082Y q11EdgeS002G012082P06LogArgument q11EdgeS002G012082P06AtanArgument q11EdgeS002G012082P06LogValue q11EdgeS002G012082P06AtanValue q11EdgeS002G012082P06
    q11EdgeS002G012082P06LogArgument_exact q11EdgeS002G012082P06AtanArgument_exact q11EdgeS002G012082P06LogValue_exact q11EdgeS002G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P06U = N3.frac (1750738844690074577001) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (1750738844690074577001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750738844690074577001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P06LogValue.lo = N3.frac (372252968979) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082P06LogValue.hi = N3.frac (93063242245) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372252968979 : Int) * (1099511627776 : Int) = (372252968979 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) = N3.frac (372252968979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93063242245 : Int) * (274877906944 : Int) = (93063242245 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) = N3.frac (93063242245) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P06AtanValue.lo = N3.frac (1599922044223) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P06AtanValue.hi = N3.frac (1599922044225) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372252968979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727258658797 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727258658797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1750738844690074577001 : Int) * (-727258658797 : Int) * (1381330696860801988880886661120000 : Int) = (-1273239984093112922007654362527797 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273239984093112922007654362527797) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1599922044223 : Int) * (4316658427690006215252770816 : Int) = (1017080936376299099076640625 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.lo) = N3.frac (1017080936376299099076640625) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273239984093112922007654362527797 : Int) * 4316658427690006215252770816 + (1017080936376299099076640625 : Int) * 1381330696860801988880886661120000) * (1381330696860801988880886661120000 : Int) = (-947774084452697210303129362527797 : Int) * 1381330696860801988880886661120000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.lo)) = N3.frac (-947774084452697210303129362527797) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93063242245 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181814664699 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181814664699) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1750738844690074577001 : Int) * (-181814664699 : Int) * (345332674215200497220221665280000 : Int) = (-318309996022840545790741071987699 : Int) * 1256312950191206245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (-318309996022840545790741071987699) (345332674215200497220221665280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1599922044225 : Int) * (4316658427690006215252770816 : Int) = (1017080936377570512193359375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.hi) = N3.frac (1017080936377570512193359375) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-318309996022840545790741071987699 : Int) * 4316658427690006215252770816 + (1017080936377570512193359375 : Int) * 345332674215200497220221665280000) * (345332674215200497220221665280000 : Int) = (-236943521112634904815272321987699 : Int) * 345332674215200497220221665280000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.hi)) = N3.frac (-236943521112634904815272321987699) (345332674215200497220221665280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381330696860801988880886661120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-754409229252 : Int) * 1381330696860801988880886661120000 ≤ (-947774084452697210303129362527797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392480588170416270267617564950528 rfl
  have hInt80 : (-947774084452697210303129362527797 : Int) * 1099511627776 < ((-754409229252 : Int)+1) * 1381330696860801988880886661120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988850108690385718613269096169471 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.lo))) = N3.frac (-754409229252) 1099511627776 := root129_rdn_cert (-754409229252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345332674215200497220221665280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-754409229249 : Int)-1) * 345332674215200497220221665280000 < (-236943521112634904815272321987699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528908289302684622162101272575 rfl
  have hInt84 : (-236943521112634904815272321987699 : Int) * 1099511627776 ≤ (-754409229249 : Int) * 345332674215200497220221665280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344803765925897812598059564007424 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.hi))) = N3.frac (-754409229249) 1099511627776 := root129_rup_cert (-754409229249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P06.g.lo = N3.frac (-188602307313) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-754409229252 : Int) * 274877906944 = (-188602307313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.lo))) = q11EdgeS002G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P06.g.hi = N3.frac (-754409229249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-754409229249 : Int) * 1099511627776 = (-754409229249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P06AtanValue.hi))) = q11EdgeS002G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P06.l.lo = N3.frac (372252968979) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372252968979 : Int) * 1099511627776 = (372252968979 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.lo) = q11EdgeS002G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P06.l.hi = N3.frac (93063242245) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93063242245 : Int) * 274877906944 = (93063242245 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P06LogValue.hi) = q11EdgeS002G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P06.a.lo = N3.frac (1599922044223) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1599922044223 : Int) * 1099511627776 = (1599922044223 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P06AtanValue.lo = q11EdgeS002G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P06.a.hi = N3.frac (1599922044225) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1599922044225 : Int) * 1099511627776 = (1599922044225 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P06AtanValue.hi = q11EdgeS002G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P06_exact : edge (q11EdgeS002G012082X - pinnedEdge 6) q11EdgeS002G012082Y = q11EdgeS002G012082P06 := by
  rw [q11EdgeS002G012082P06U_exact]
  exact q11EdgeS002G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
