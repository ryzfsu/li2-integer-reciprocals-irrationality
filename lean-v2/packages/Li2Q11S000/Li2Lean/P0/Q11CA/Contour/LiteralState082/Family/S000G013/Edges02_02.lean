/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P02U : Rat := ((23829128564244599581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082P02LogArgument : Rat := ((567915223718903538877008892323025375561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082P02AtanArgument : Rat := ((23829128564244599581 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082P02U_exact : q11EdgeS000G013082X - pinnedEdge 2 = q11EdgeS000G013082P02U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (16 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (23829128564244599581 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 2) = N3.frac (23829128564244599581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P02U = N3.frac (23829128564244599581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23829128564244599581 : Int) * 12501340258005845000 = (23829128564244599581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 2) = q11EdgeS000G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P02LogArgument_exact : q11EdgeS000G013082P02U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P02LogArgument := by
  have hBridge1 : q11EdgeS000G013082P02U = N3.frac (23829128564244599581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23829128564244599581 : Int) * (23829128564244599581 : Int) * (156283508246437647231616054164025000000 : Int) = (567827368131297891820758892323025375561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082P02U * q11EdgeS000G013082P02U) = N3.frac (567827368131297891820758892323025375561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02U ^ 2) = (q11EdgeS000G013082P02U * q11EdgeS000G013082P02U) := pow_two q11EdgeS000G013082P02U
  have hBridge8 : (q11EdgeS000G013082P02U ^ 2) = N3.frac (567827368131297891820758892323025375561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((567827368131297891820758892323025375561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P02U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P02LogArgument = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 = (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P02U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P02AtanArgument_exact : q11EdgeS000G013082P02U / q11EdgeS000G013082Y = q11EdgeS000G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P02U = N3.frac (23829128564244599581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23829128564244599581 : Int) * 2500268051601169 * (296404432500000000 : Int) = (23829128564244599581 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P02U / q11EdgeS000G013082Y) = N3.frac (23829128564244599581) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P02AtanArgument = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23829128564244599581 : Int) * 296404432500000000 = (23829128564244599581 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P02U / q11EdgeS000G013082Y) = q11EdgeS000G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P02LogK : Int := 2
def q11EdgeS000G013082P02LogDown : Rat := ((499436408131 : Rat) / 549755813888)
def q11EdgeS000G013082P02LogUp : Rat := ((998872816263 : Rat) / 1099511627776)
def q11EdgeS000G013082P02LogY : Rat := ((-50319405757 : Rat) / 1049192222019)
theorem q11EdgeS000G013082P02LogK_exact : logRed q11EdgeS000G013082P02LogArgument = q11EdgeS000G013082P02LogK := by
  have hBridge1 : q11EdgeS000G013082P02LogArgument = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41612452111212535063514446279557682041 : Int) * 567915223718903538877008892323025375561 + (-151214579934860826318459896200983746906 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P02LogArgument.num = (567915223718903538877008892323025375561 : Int) ∧ q11EdgeS000G013082P02LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (41612452111212535063514446279557682041) (-151214579934860826318459896200983746906) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 567915223718903538877008892323025375561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (567915223718903538877008892323025375561 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 567915223718903538877008892323025375561 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567915223718903538877008892323025375561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P02LogArgument / pow2z (2 : Int)) = N3.frac (567915223718903538877008892323025375561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (625134032985750588926464216656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625134032985750588926464216656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (567915223718903538877008892323025375561 : Int) * 3 ≤ (4 : Int) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796790460786291739074830189655323873317 rfl
  have hBridge42 : (q11EdgeS000G013082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (625134032985750588926464216656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625134032985750588926464216656099999999 rfl
  have hInt45 : (2 : Int) * 625134032985750588926464216656100000000 ≤ (567915223718903538877008892323025375561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453477605185209438778098243656876126683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 567915223718903538877008892323025375561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G013082P02LogDown_exact : rdn (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK) = q11EdgeS000G013082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogArgument = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567915223718903538877008892323025375561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK) = N3.frac (567915223718903538877008892323025375561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998872816262 : Int) * 625134032985750588926464216656100000000 ≤ (567915223718903538877008892323025375561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244139015684562946870005346530639182336 rfl
  have hInt18 : (567915223718903538877008892323025375561 : Int) * 1099511627776 < ((998872816262 : Int)+1) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380995017301187642056458870125460817663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK)) = N3.frac (998872816262) 1099511627776 := root129_rdn_cert (998872816262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P02LogDown = N3.frac (499436408131) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998872816262 : Int) * 549755813888 = (499436408131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK)) = q11EdgeS000G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P02LogUp_exact : rup (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK) = q11EdgeS000G013082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogArgument = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567915223718903538877008892323025375561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (567915223718903538877008892323025375561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK) = N3.frac (567915223718903538877008892323025375561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998872816263 : Int)-1) * 625134032985750588926464216656100000000 < (567915223718903538877008892323025375561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244139015684562946870005346530639182335 rfl
  have hInt18 : (567915223718903538877008892323025375561 : Int) * 1099511627776 ≤ (998872816263 : Int) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380995017301187642056458870125460817664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK)) = N3.frac (998872816263) 1099511627776 := root129_rup_cert (998872816263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P02LogUp = N3.frac (998872816263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998872816263 : Int) * 1099511627776 = (998872816263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P02LogArgument / pow2z q11EdgeS000G013082P02LogK)) = q11EdgeS000G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P02LogY_exact : logCoordinate q11EdgeS000G013082P02LogDown = q11EdgeS000G013082P02LogY := by
  have hBridge1 : q11EdgeS000G013082P02LogDown = N3.frac (499436408131) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499436408131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50319405757 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P02LogDown - (1 : Rat)) = N3.frac (-50319405757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499436408131 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049192222019 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P02LogDown + (1 : Rat)) = N3.frac (1049192222019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50319405757 : Int) * 549755813888 * (1049192222019 : Int) = (-50319405757 : Int) * 549755813888 * (1049192222019 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P02LogDown - (1 : Rat)) / (q11EdgeS000G013082P02LogDown + (1 : Rat))) = N3.frac (-50319405757) (1049192222019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P02LogDown = ((q11EdgeS000G013082P02LogDown - (1 : Rat)) / (q11EdgeS000G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P02LogDown = N3.frac (-50319405757) (1049192222019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt23 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50319405757 : Int) * 1049192222019 = (-50319405757 : Int) * 1049192222019 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P02LogDown = q11EdgeS000G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P02LogH0 : Rat := ((207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884 : Rat) / 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795)
def q11EdgeS000G013082P02LogH1 : Rat := ((62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961 : Rat) / 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595)
def q11EdgeS000G013082P02LogH2 : Rat := ((34293678660011413935108970536018388638885515499553867940907250202334435104 : Rat) / 171186632595159742844827605739112290553903976358779326102847075698927281395)
def q11EdgeS000G013082P02LogH3 : Rat := ((4451121088904867021649854241443576885457471233485 : Rat) / 31102100469645598236829199535744012826208971006239)
def q11EdgeS000G013082P02LogH4 : Rat := ((449319847761424848721756 : Rat) / 4036282502065610824266657)
def q11EdgeS000G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P02LogP1 : Rat := ((2532042595737604743049 : Rat) / 1100804318745166588436361)
def q11EdgeS000G013082P02LogP2 : Rat := ((6411239706629627280892257101278381313816401 : Rat) / 1211770148168010320915423358535481019202946922321)
def q11EdgeS000G013082P02LogP3 : Rat := ((16233532028670480980627316958461264285877275359996784493166946649 : Rat) / 1333921812429816178011643681083991874446005010587890852749457732718913881)
def q11EdgeS000G013082P02LogP4 : Rat := ((41103994575864349282870938184196620501369619204060005571192842560909147534295536592801 : Rat) / 1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041)
def q11EdgeS000G013082P02LogP5 : Rat := ((104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249 : Rat) / 1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801)
def q11EdgeS000G013082P02LogP6 : Rat := ((263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201 : Rat) / 1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161)
theorem q11EdgeS000G013082P02LogH6_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 6 0 = q11EdgeS000G013082P02LogH6 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P02LogH5_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 5 1 = q11EdgeS000G013082P02LogH5 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100804318745166588436361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH6)) = q11EdgeS000G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 5 0 q11EdgeS000G013082P02LogH6 q11EdgeS000G013082P02LogH5 q11EdgeS000G013082P02LogH6_exact hBridge32
theorem q11EdgeS000G013082P02LogH4_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 4 2 = q11EdgeS000G013082P02LogH4 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH4 = N3.frac (449319847761424848721756) (4036282502065610824266657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12108847506196832472799971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (1 : Int) * (12108847506196832472799971 : Int) = (2532042595737604743049 : Int) * 1100804318745166588436361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH5) = N3.frac (2532042595737604743049) (12108847506196832472799971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12108847506196832472799971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4036282502065610824266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12108847506196832472799971 + (2532042595737604743049 : Int) * 9) * (4036282502065610824266657 : Int) = (449319847761424848721756 : Int) * 9 * 12108847506196832472799971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH5)) = N3.frac (449319847761424848721756) (4036282502065610824266657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4036282502065610824266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4036282502065610824266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449319847761424848721756 : Int) * 4036282502065610824266657 = (449319847761424848721756 : Int) * 4036282502065610824266657 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH5)) = q11EdgeS000G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 4 1 q11EdgeS000G013082P02LogH5 q11EdgeS000G013082P02LogH4 q11EdgeS000G013082P02LogH5_exact hBridge32
theorem q11EdgeS000G013082P02LogH3_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 3 3 = q11EdgeS000G013082P02LogH3 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH3 = N3.frac (4451121088904867021649854241443576885457471233485) (31102100469645598236829199535744012826208971006239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH4 = N3.frac (449319847761424848721756) (4036282502065610824266657) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4036282502065610824266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4443157209949371176689885647963430403744138715177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (449319847761424848721756 : Int) * (4443157209949371176689885647963430403744138715177 : Int) = (1137696993642263565709799068592354530476074044 : Int) * 1100804318745166588436361 * 4036282502065610824266657 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH4) = N3.frac (1137696993642263565709799068592354530476074044) (4443157209949371176689885647963430403744138715177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4443157209949371176689885647963430403744138715177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31102100469645598236829199535744012826208971006239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4443157209949371176689885647963430403744138715177 + (1137696993642263565709799068592354530476074044 : Int) * 7) * (31102100469645598236829199535744012826208971006239 : Int) = (4451121088904867021649854241443576885457471233485 : Int) * 7 * 4443157209949371176689885647963430403744138715177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH4)) = N3.frac (4451121088904867021649854241443576885457471233485) (31102100469645598236829199535744012826208971006239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31102100469645598236829199535744012826208971006239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31102100469645598236829199535744012826208971006239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4451121088904867021649854241443576885457471233485 : Int) * 31102100469645598236829199535744012826208971006239 = (4451121088904867021649854241443576885457471233485 : Int) * 31102100469645598236829199535744012826208971006239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH4)) = q11EdgeS000G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 3 2 q11EdgeS000G013082P02LogH4 q11EdgeS000G013082P02LogH3 q11EdgeS000G013082P02LogH4_exact hBridge32
theorem q11EdgeS000G013082P02LogH2_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 2 4 = q11EdgeS000G013082P02LogH2 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH2 = N3.frac (34293678660011413935108970536018388638885515499553867940907250202334435104) (171186632595159742844827605739112290553903976358779326102847075698927281395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH3 = N3.frac (4451121088904867021649854241443576885457471233485) (31102100469645598236829199535744012826208971006239) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31102100469645598236829199535744012826208971006239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34237326519031948568965521147822458110780795271755865220569415139785456279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (4451121088904867021649854241443576885457471233485 : Int) * (34237326519031948568965521147822458110780795271755865220569415139785456279 : Int) = (11270428195893073228689877639186105620944045559600544067567012509795765 : Int) * 1100804318745166588436361 * 31102100469645598236829199535744012826208971006239 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH3) = N3.frac (11270428195893073228689877639186105620944045559600544067567012509795765) (34237326519031948568965521147822458110780795271755865220569415139785456279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34237326519031948568965521147822458110780795271755865220569415139785456279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171186632595159742844827605739112290553903976358779326102847075698927281395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34237326519031948568965521147822458110780795271755865220569415139785456279 + (11270428195893073228689877639186105620944045559600544067567012509795765 : Int) * 5) * (171186632595159742844827605739112290553903976358779326102847075698927281395 : Int) = (34293678660011413935108970536018388638885515499553867940907250202334435104 : Int) * 5 * 34237326519031948568965521147822458110780795271755865220569415139785456279 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH3)) = N3.frac (34293678660011413935108970536018388638885515499553867940907250202334435104) (171186632595159742844827605739112290553903976358779326102847075698927281395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171186632595159742844827605739112290553903976358779326102847075698927281395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171186632595159742844827605739112290553903976358779326102847075698927281395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34293678660011413935108970536018388638885515499553867940907250202334435104 : Int) * 171186632595159742844827605739112290553903976358779326102847075698927281395 = (34293678660011413935108970536018388638885515499553867940907250202334435104 : Int) * 171186632595159742844827605739112290553903976358779326102847075698927281395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH3)) = q11EdgeS000G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 2 3 q11EdgeS000G013082P02LogH3 q11EdgeS000G013082P02LogH2 q11EdgeS000G013082P02LogH3_exact hBridge32
theorem q11EdgeS000G013082P02LogH1_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 1 5 = q11EdgeS000G013082P02LogH1 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH1 = N3.frac (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961) (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH2 = N3.frac (34293678660011413935108970536018388638885515499553867940907250202334435104) (171186632595159742844827605739112290553903976358779326102847075698927281395) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171186632595159742844827605739112290553903976358779326102847075698927281395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (34293678660011413935108970536018388638885515499553867940907250202334435104 : Int) * (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) = (86833055131686603306095172970811771908956953924927268633158438093320129120025299144850485592096 : Int) * 1100804318745166588436361 * 171186632595159742844827605739112290553903976358779326102847075698927281395 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH2) = N3.frac (86833055131686603306095172970811771908956953924927268633158438093320129120025299144850485592096) (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 + (86833055131686603306095172970811771908956953924927268633158438093320129120025299144850485592096 : Int) * 3) * (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) = (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961 : Int) * 3 * 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH2)) = N3.frac (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961) (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961 : Int) * 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 = (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961 : Int) * 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH2)) = q11EdgeS000G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 1 4 q11EdgeS000G013082P02LogH2 q11EdgeS000G013082P02LogH1 q11EdgeS000G013082P02LogH2_exact hBridge32
theorem q11EdgeS000G013082P02LogH0_exact : hsum (q11EdgeS000G013082P02LogY ^ 2) 0 6 = q11EdgeS000G013082P02LogH0 := by
  have hBridge1 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt2 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge6 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge8 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P02LogH0 = N3.frac (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884) (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P02LogH1 = N3.frac (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961) (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595) := rfl
  have hInt19 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2532042595737604743049 : Int) * (62901161212529669876706019652874309069556774121243671850113331880741059238962983281240729717859961 : Int) * (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) = (159268419511483166682759712482681403881882468761326506142706683246727940761895826208033770866885804842494149799570161089 : Int) * 1100804318745166588436361 * 188442984472193949820199773439710491892943451501956233744440520327943217329528873946287637696803595 := rfl
  have hBridge23 : ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH1) = N3.frac (159268419511483166682759712482681403881882468761326506142706683246727940761895826208033770866885804842494149799570161089) (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 + (159268419511483166682759712482681403881882468761326506142706683246727940761895826208033770866885804842494149799570161089 : Int) * 1) * (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) = (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884 : Int) * 1 * 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH1)) = N3.frac (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884) (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884 : Int) * 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 = (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884 : Int) * 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P02LogY ^ 2) * q11EdgeS000G013082P02LogH1)) = q11EdgeS000G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 0 5 q11EdgeS000G013082P02LogH1 q11EdgeS000G013082P02LogH0 q11EdgeS000G013082P02LogH1_exact hBridge32
theorem q11EdgeS000G013082P02LogP0_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P02LogP0 := by
  have hBridge1 : q11EdgeS000G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P02LogP1_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P02LogP1 := by
  have hBridge1 : q11EdgeS000G013082P02LogP1 = N3.frac (2532042595737604743049) (1100804318745166588436361) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2532042595737604743049 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP0 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2532042595737604743049 : Int) * 1100804318745166588436361 = (2532042595737604743049 : Int) * 1100804318745166588436361 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP0 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 0 q11EdgeS000G013082P02LogP0 q11EdgeS000G013082P02LogP1 q11EdgeS000G013082P02LogP0_exact hBridge19
theorem q11EdgeS000G013082P02LogP2_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P02LogP2 := by
  have hBridge1 : q11EdgeS000G013082P02LogP2 = N3.frac (6411239706629627280892257101278381313816401) (1211770148168010320915423358535481019202946922321) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP1 = N3.frac (2532042595737604743049) (1100804318745166588436361) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211770148168010320915423358535481019202946922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532042595737604743049 : Int) * (2532042595737604743049 : Int) * (1211770148168010320915423358535481019202946922321 : Int) = (6411239706629627280892257101278381313816401 : Int) * 1100804318745166588436361 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP1 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (6411239706629627280892257101278381313816401) (1211770148168010320915423358535481019202946922321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211770148168010320915423358535481019202946922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211770148168010320915423358535481019202946922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6411239706629627280892257101278381313816401 : Int) * 1211770148168010320915423358535481019202946922321 = (6411239706629627280892257101278381313816401 : Int) * 1211770148168010320915423358535481019202946922321 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP1 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 1 q11EdgeS000G013082P02LogP1 q11EdgeS000G013082P02LogP2 q11EdgeS000G013082P02LogP1_exact hBridge19
theorem q11EdgeS000G013082P02LogP3_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P02LogP3 := by
  have hBridge1 : q11EdgeS000G013082P02LogP3 = N3.frac (16233532028670480980627316958461264285877275359996784493166946649) (1333921812429816178011643681083991874446005010587890852749457732718913881) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP2 = N3.frac (6411239706629627280892257101278381313816401) (1211770148168010320915423358535481019202946922321) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1211770148168010320915423358535481019202946922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1333921812429816178011643681083991874446005010587890852749457732718913881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6411239706629627280892257101278381313816401 : Int) * (2532042595737604743049 : Int) * (1333921812429816178011643681083991874446005010587890852749457732718913881 : Int) = (16233532028670480980627316958461264285877275359996784493166946649 : Int) * 1211770148168010320915423358535481019202946922321 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP2 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (16233532028670480980627316958461264285877275359996784493166946649) (1333921812429816178011643681083991874446005010587890852749457732718913881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1333921812429816178011643681083991874446005010587890852749457732718913881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1333921812429816178011643681083991874446005010587890852749457732718913881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16233532028670480980627316958461264285877275359996784493166946649 : Int) * 1333921812429816178011643681083991874446005010587890852749457732718913881 = (16233532028670480980627316958461264285877275359996784493166946649 : Int) * 1333921812429816178011643681083991874446005010587890852749457732718913881 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP2 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 2 q11EdgeS000G013082P02LogP2 q11EdgeS000G013082P02LogP3 q11EdgeS000G013082P02LogP2_exact hBridge19
theorem q11EdgeS000G013082P02LogP4_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P02LogP4 := by
  have hBridge1 : q11EdgeS000G013082P02LogP4 = N3.frac (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801) (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP3 = N3.frac (16233532028670480980627316958461264285877275359996784493166946649) (1333921812429816178011643681083991874446005010587890852749457732718913881) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1333921812429816178011643681083991874446005010587890852749457732718913881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16233532028670480980627316958461264285877275359996784493166946649 : Int) * (2532042595737604743049 : Int) * (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 : Int) = (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801 : Int) * 1333921812429816178011643681083991874446005010587890852749457732718913881 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP3 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801) (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801 : Int) * 1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 = (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801 : Int) * 1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP3 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 3 q11EdgeS000G013082P02LogP3 q11EdgeS000G013082P02LogP4 q11EdgeS000G013082P02LogP3_exact hBridge19
theorem q11EdgeS000G013082P02LogP5_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P02LogP5 := by
  have hBridge1 : q11EdgeS000G013082P02LogP5 = N3.frac (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249) (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP4 = N3.frac (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801) (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41103994575864349282870938184196620501369619204060005571192842560909147534295536592801 : Int) * (2532042595737604743049 : Int) * (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 : Int) = (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249 : Int) * 1468386891991121686910647585244497339425533388326931691515120937620336758411913303477566008027041 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP4 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249) (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249 : Int) * 1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 = (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249 : Int) * 1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP4 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 4 q11EdgeS000G013082P02LogP4 q11EdgeS000G013082P02LogP5 q11EdgeS000G013082P02LogP4_exact hBridge19
theorem q11EdgeS000G013082P02LogP6_exact : (q11EdgeS000G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P02LogP6 := by
  have hBridge1 : q11EdgeS000G013082P02LogP6 = N3.frac (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201) (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161) := rfl
  have hBridge2 : q11EdgeS000G013082P02LogP5 = N3.frac (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249) (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801) := rfl
  have hBridge3 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hInt4 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge8 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge10 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge9.trans hBridge8
  have hInt11 : (1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104077065121055992683604832459869404740902042561016834567783238630268048595542824870220993542355558548190249 : Int) * (2532042595737604743049 : Int) * (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 : Int) = (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201 : Int) * 1616406632292619221424380388317565129368237112463133900299612982363794807609093856247482580907756691328102934534795637801 * 1100804318745166588436361 := rfl
  have hBridge15 : (q11EdgeS000G013082P02LogP5 * (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201) (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201 : Int) * 1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 = (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201 : Int) * 1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 := rfl
  have hBridge19 : (q11EdgeS000G013082P02LogP5 * (q11EdgeS000G013082P02LogY ^ 2)) = q11EdgeS000G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02LogY ^ 2) 5 q11EdgeS000G013082P02LogP5 q11EdgeS000G013082P02LogP6 q11EdgeS000G013082P02LogP5_exact hBridge19
def q11EdgeS000G013082P02LogPositive : QI := ⟨((709350165893 : Rat) / 549755813888), ((354675082947 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P02LogPositive_exact : logPos q11EdgeS000G013082P02LogArgument q11EdgeS000G013082P02LogK = q11EdgeS000G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P02LogArgument q11EdgeS000G013082P02LogK q11EdgeS000G013082P02LogDown q11EdgeS000G013082P02LogUp q11EdgeS000G013082P02LogY q11EdgeS000G013082P02LogH0 q11EdgeS000G013082P02LogP6 q11EdgeS000G013082P02LogPositive
    q11EdgeS000G013082P02LogDown_exact q11EdgeS000G013082P02LogUp_exact q11EdgeS000G013082P02LogY_exact q11EdgeS000G013082P02LogH0_exact q11EdgeS000G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02LogDown = N3.frac (499436408131) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082P02LogUp = N3.frac (998872816263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P02LogY = N3.frac (-50319405757) (1049192222019) := rfl
  have hBridge7 : q11EdgeS000G013082P02LogH0 = N3.frac (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884) (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795) := rfl
  have hBridge8 : q11EdgeS000G013082P02LogP6 = N3.frac (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201) (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499436408131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499436408130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049192222019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049192222018 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50319405757 : Int) * 1 < (0 : Int) * 1049192222019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50319405756 rfl
  have hBridge16 : q11EdgeS000G013082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P02LogY) = N3.frac (50319405757) (1049192222019) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50319405757) (1049192222019))
  have hInt18 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50319405757 : Int) * (207598119563730949916144909546570206339472311901530177044593039419933728250595607377968298320695661191949037415098343678884 : Int) * (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) = (-10446214012717577489609540828683929100483120947839957207886924233509541185891494144573849665481906686027081875355907993636400108935188 : Int) * 1049192222019 * 207438851144219466749462149834087524935590429432768850538450332736687000309833711551760264549828775387106543265298773517795 := rfl
  have hBridge22 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0) = N3.frac (-10446214012717577489609540828683929100483120947839957207886924233509541185891494144573849665481906686027081875355907993636400108935188) (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10446214012717577489609540828683929100483120947839957207886924233509541185891494144573849665481906686027081875355907993636400108935188 : Int) * (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) = (-20892428025435154979219081657367858200966241895679914415773848467019082371782988289147699330963813372054163750711815987272800217870376 : Int) * 1 * 217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) = N3.frac (-20892428025435154979219081657367858200966241895679914415773848467019082371782988289147699330963813372054163750711815987272800217870376) (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1866877454108224506687499638607507401748266302811658617518031506898339669440639117701902677946514106923311195262415150930130986997635716164795602932546903059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50319405757 : Int) * (263527562125870341730806339499159927342875577375007145161393659104421252014852274416334913377539173592688730692790899097612329201 : Int) * (1866877454108224506687499638607507401748266302811658617518031506898339669440639117701902677946514106923311195262415150930130986997635716164795602932546903059 : Int) = (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 1049192222019 * 1779347401676045694185154539220354099711463143993018295347374543619843526739242345139932874367853808117843607982995629163608182031992952294482161 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) = N3.frac (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157) (1866877454108224506687499638607507401748266302811658617518031506898339669440639117701902677946514106923311195262415150930130986997635716164795602932546903059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049192222019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50319405757 : Int) * (-50319405757 : Int) * (1100804318745166588436361 : Int) = (2532042595737604743049 : Int) * 1049192222019 * 1049192222019 := rfl
  have hBridge37 : (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) = N3.frac (2532042595737604743049) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P02LogY ^ 2) = (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogY) := pow_two q11EdgeS000G013082P02LogY
  have hBridge39 : (q11EdgeS000G013082P02LogY ^ 2) = N3.frac (2532042595737604743049) (1100804318745166588436361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100804318745166588436361 - (2532042595737604743049 : Int) * 1) * (1100804318745166588436361 : Int) = (1098272276149428983693312 : Int) * 1 * 1100804318745166588436361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2)) = N3.frac (1098272276149428983693312) (1100804318745166588436361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1866877454108224506687499638607507401748266302811658617518031506898339669440639117701902677946514106923311195262415150930130986997635716164795602932546903059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100804318745166588436361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1862583309223134814877875628221183262355776478844574250828526975243173434908704031600308112896238912292027208386453169768135614261324942189339130963142115328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098272276149428983693312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 1100804318745166588436361 * (1862583309223134814877875628221183262355776478844574250828526975243173434908704031600308112896238912292027208386453169768135614261324942189339130963142115328 : Int) = (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 1866877454108224506687499638607507401748266302811658617518031506898339669440639117701902677946514106923311195262415150930130986997635716164795602932546903059 * (1098272276149428983693312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))) = N3.frac (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157) (1862583309223134814877875628221183262355776478844574250828526975243173434908704031600308112896238912292027208386453169768135614261324942189339130963142115328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1862583309223134814877875628221183262355776478844574250828526975243173434908704031600308112896238912292027208386453169768135614261324942189339130963142115328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * (931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 : Int) = (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 1 * 1862583309223134814877875628221183262355776478844574250828526975243173434908704031600308112896238912292027208386453169768135614261324942189339130963142115328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2)))) = N3.frac (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157) (931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G013082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G013082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998872816263 : Int) * 549755813888 - (499436408131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998872816262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499436408131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998872816262 : Int) = (1 : Int) * 1099511627776 * (499436408131 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) / q11EdgeS000G013082P02LogDown) = N3.frac (1) (998872816262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20892428025435154979219081657367858200966241895679914415773848467019082371782988289147699330963813372054163750711815987272800217870376 : Int) * 931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 - (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105) * (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) = (-34418361722674186859561052676352426651247987661497780403899446317482767972503236384456857501595317521858390161650788053428870851113241735669584600366396098413 : Int) * 217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 * 931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) = N3.frac (-34418361722674186859561052676352426651247987661497780403899446317482767972503236384456857501595317521858390161650788053428870851113241735669584600366396098413) (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34418361722674186859561052676352426651247987661497780403899446317482767972503236384456857501595317521858390161650788053428870851113241735669584600366396098413 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) * (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Int) = (44120189712099728875180065539988228272001289756385874126332715165434116058300603051938678581737288715637051258699720559294540252658024905192098462681788304663856671476758051 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogK : Rat) * L2.lo)) = N3.frac (44120189712099728875180065539988228272001289756385874126332715165434116058300603051938678581737288715637051258699720559294540252658024905192098462681788304663856671476758051) (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20892428025435154979219081657367858200966241895679914415773848467019082371782988289147699330963813372054163750711815987272800217870376 : Int) * 931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 + (13260550326764695232324693864046124544600795041098633488150366784082310212789305386769866855049841006172963688331844966449599942950978610157 : Int) * 217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105) * (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) = (-34418361722674176648937301067537097761233712345981881061287264671534982096720812641077993653830169709060911773273213300246830835592617569477628528112866277523 : Int) * 217643229165072202946263480157563002476500192512277168068045209200874531095586173279385260493826127594383971011612980003050769287328105 * 931291654611567407438937814110591631177888239422287125414263487621586717454352015800154056448119456146013604193226584884067807130662471094669565481571057664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) = N3.frac (-34418361722674176648937301067537097761233712345981881061287264671534982096720812641077993653830169709060911773273213300246830835592617569477628528112866277523) (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998872816262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34418361722674176648937301067537097761233712345981881061287264671534982096720812641077993653830169709060911773273213300246830835592617569477628528112866277523 : Int) * 998872816262 + (1 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) * (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) = (-34418361722315224757176730764638073188046175185266565092502137817644518221072594629306520630783226183375628946548783613682418758028890836300009799845351110803 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 * 998872816262 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) / q11EdgeS000G013082P02LogDown)) = N3.frac (-34418361722315224757176730764638073188046175185266565092502137817644518221072594629306520630783226183375628946548783613682418758028890836300009799845351110803) (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34418361722315224757176730764638073188046175185266565092502137817644518221072594629306520630783226183375628946548783613682418758028890836300009799845351110803 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640) * (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Int) = (44120189712133962169009164859996054158434871546651565012582665807466110957859588250972316452835992328026508945940994097977371308138327274284115351492103922258851747219556829 : Int) * 358547287025453451863991058432577778003486972177580543284491442734310886219925526083059311732525990616215237614392235180366105745305051371447782710404857200640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) / q11EdgeS000G013082P02LogDown)) + ((q11EdgeS000G013082P02LogK : Rat) * L2.hi)) = N3.frac (44120189712133962169009164859996054158434871546651565012582665807466110957859588250972316452835992328026508945940994097977371308138327274284115351492103922258851747219556829) (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418700331786 : Int) * 34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 ≤ (44120189712099728875180065539988228272001289756385874126332715165434116058300603051938678581737288715637051258699720559294540252658024905192098462681788304663856671476758051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14735795445014035283244927973699063308407775882844902108280882102501001487930138005597435158206862750753654086826384691855237726073816792627687742198957369367514406323224576 rfl
  have hInt115 : (44120189712099728875180065539988228272001289756385874126332715165434116058300603051938678581737288715637051258699720559294540252658024905192098462681788304663856671476758051 : Int) * 1099511627776 < ((1418700331786 : Int)+1) * 34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19457938440317447781787178276356037895843224729183271651607904474181173787865371912907214169312171693694362806025658000364125080752302761076362580372306630632485593676775423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogK : Rat) * L2.lo))) = N3.frac (1418700331786) 1099511627776 := root129_rdn_cert (1418700331786 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418700331788 : Int)-1) * 34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 < (44120189712133962169009164859996054158434871546651565012582665807466110957859588250972316452835992328026508945940994097977371308138327274284115351492103922258851747219556829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18181966181849641515992187175021591629218793136748015168647091812448266928301145917747660252391810866834612562409618794787298264280337781636962221815475410036611115126882303 rfl
  have hInt119 : (44120189712133962169009164859996054158434871546651565012582665807466110957859588250972316452835992328026508945940994097977371308138327274284115351492103922258851747219556829 : Int) * 1099511627776 ≤ (1418700331788 : Int) * 34193733885331483065032106250055101204251000612028173759888786576682175275795509918504649327519034444448016892852042692219362806826119553704050322571264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16011767703481841549039919075033509575032207475280158591241694764233908347494364000756989075127223577613404330442423897432064542545781772067088100755788589963388884873117696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) / q11EdgeS000G013082P02LogDown)) + ((q11EdgeS000G013082P02LogK : Rat) * L2.hi))) = N3.frac (1418700331788) 1099511627776 := root129_rup_cert (1418700331788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P02LogPositive.lo = N3.frac (709350165893) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G013082P02LogPositive.hi = N3.frac (354675082947) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418700331786 : Int) * 549755813888 = (709350165893 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogK : Rat) * L2.lo))) = q11EdgeS000G013082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418700331788 : Int) * 274877906944 = (354675082947 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P02LogY * q11EdgeS000G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P02LogY) * q11EdgeS000G013082P02LogP6) / ((1 : Rat) - (q11EdgeS000G013082P02LogY ^ 2))))) + ((q11EdgeS000G013082P02LogUp - q11EdgeS000G013082P02LogDown) / q11EdgeS000G013082P02LogDown)) + ((q11EdgeS000G013082P02LogK : Rat) * L2.hi))) = q11EdgeS000G013082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P02LogValue : QI := ⟨((709350165893 : Rat) / 549755813888), ((354675082947 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P02LogValue_exact : logI q11EdgeS000G013082P02LogArgument = q11EdgeS000G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P02LogArgument q11EdgeS000G013082P02LogK q11EdgeS000G013082P02LogPositive q11EdgeS000G013082P02LogValue q11EdgeS000G013082P02LogK_exact q11EdgeS000G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02LogArgument = N3.frac (567915223718903538877008892323025375561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (567915223718903538877008892323025375561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567915223718903538877008892323025375560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P02LogPositive.lo = N3.frac (709350165893) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G013082P02LogPositive.hi = N3.frac (354675082947) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G013082P02LogValue.lo = N3.frac (709350165893) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G013082P02LogValue.hi = N3.frac (354675082947) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (709350165893 : Int) * 549755813888 = (709350165893 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G013082P02LogPositive.lo = q11EdgeS000G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354675082947 : Int) * 274877906944 = (354675082947 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G013082P02LogPositive.hi = q11EdgeS000G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P02AtanMagnitude : Rat := ((23829128564244599581 : Rat) / 296404432500000000)
def q11EdgeS000G013082P02AtanReduced : Rat := ((296404432500000000 : Rat) / 23829128564244599581)
def q11EdgeS000G013082P02AtanRatio : Rat := ((296404432500000000 : Rat) / 23829128564244599581)
def q11EdgeS000G013082P02AtanDown : Rat := ((3419135945 : Rat) / 274877906944)
def q11EdgeS000G013082P02AtanUp : Rat := ((13676543781 : Rat) / 1099511627776)
def q11EdgeS000G013082P02AtanIndex : Nat := 0
theorem q11EdgeS000G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P02AtanArgument = q11EdgeS000G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P02AtanArgument = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (23829128564244599581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23829128564244599581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P02AtanMagnitude = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23829128564244599581 : Int) * 296404432500000000 = (23829128564244599581 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082P02AtanArgument = q11EdgeS000G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P02AtanMagnitude = q11EdgeS000G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P02AtanMagnitude = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (23829128564244599581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23532724131744599580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (23829128564244599581 : Int) = (296404432500000000 : Int) * 1 * (23829128564244599581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P02AtanMagnitude) = N3.frac (296404432500000000) (23829128564244599581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P02AtanReduced = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hInt14 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 23829128564244599581 = (296404432500000000 : Int) * 23829128564244599581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P02AtanMagnitude) = q11EdgeS000G013082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P02AtanIndex_exact : atIdx q11EdgeS000G013082P02AtanReduced = q11EdgeS000G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P02AtanReduced = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23829128564244599581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23829128564244599580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 23829128564244599581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21457893104244599580 rfl
  have hBridge13 : q11EdgeS000G013082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P02AtanIndex]
theorem q11EdgeS000G013082P02AtanRatio_exact : (q11EdgeS000G013082P02AtanReduced - (q11EdgeS000G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P02AtanReduced * ((q11EdgeS000G013082P02AtanIndex : Rat) / 4)) = q11EdgeS000G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P02AtanReduced = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 23829128564244599581) * (23829128564244599581 : Int) = (296404432500000000 : Int) * 23829128564244599581 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P02AtanReduced - ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (23829128564244599581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23829128564244599581 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P02AtanReduced * ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P02AtanReduced * ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (23829128564244599581 : Int) = (296404432500000000 : Int) * 23829128564244599581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P02AtanReduced - ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P02AtanReduced * ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (23829128564244599581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P02AtanRatio = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hInt35 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23829128564244599581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 23829128564244599581 = (296404432500000000 : Int) * 23829128564244599581 := rfl
  have hBridge38 : ((q11EdgeS000G013082P02AtanReduced - ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P02AtanReduced * ((q11EdgeS000G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P02AtanDown_exact : rdn q11EdgeS000G013082P02AtanRatio = q11EdgeS000G013082P02AtanDown := by
  have hBridge1 : q11EdgeS000G013082P02AtanRatio = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hInt2 : 0 < (23829128564244599581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13676543780 : Int) * 23829128564244599581 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9956708321883843820 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((13676543780 : Int)+1) * 23829128564244599581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13872420242360755760 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P02AtanRatio) = N3.frac (13676543780) 1099511627776 := root129_rdn_cert (13676543780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13676543780 : Int) * 274877906944 = (3419135945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P02AtanRatio) = q11EdgeS000G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P02AtanUp_exact : rup q11EdgeS000G013082P02AtanRatio = q11EdgeS000G013082P02AtanUp := by
  have hBridge1 : q11EdgeS000G013082P02AtanRatio = N3.frac (296404432500000000) (23829128564244599581) := rfl
  have hInt2 : 0 < (23829128564244599581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13676543781 : Int)-1) * 23829128564244599581 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9956708321883843819 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (13676543781 : Int) * 23829128564244599581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13872420242360755761 rfl
  have hBridge5 : (rup q11EdgeS000G013082P02AtanRatio) = N3.frac (13676543781) 1099511627776 := root129_rup_cert (13676543781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P02AtanUp = N3.frac (13676543781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13676543781 : Int) * 1099511627776 = (13676543781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P02AtanRatio) = q11EdgeS000G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P02AtanH0 : Rat := ((1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G013082P02AtanH1 : Rat := ((7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G013082P02AtanH2 : Rat := ((298898855873506686289011353231255089921287442036355278307082180389862133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G013082P02AtanH3 : Rat := ((565122080167392034163659555457676110532947019679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G013082P02AtanH4 : Rat := ((831031286569564038223271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P02AtanP1 : Rat := ((11690490610391043025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G013082P02AtanP2 : Rat := ((136667570711641141723889905147401150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G013082P02AtanP3 : Rat := ((1597710952149394685283295703573647440560560948078880640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G013082P02AtanP4 : Rat := ((18678024884221431609292403162133171781218713305289161117370980455573937890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G013082P02AtanP5 : Rat := ((218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G013082P02AtanP6 : Rat := ((2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G013082P02AtanH6_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 6 0 = q11EdgeS000G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P02AtanH5_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 5 1 = q11EdgeS000G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11690490610391043025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH6)) = q11EdgeS000G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 5 0 q11EdgeS000G013082P02AtanH6 q11EdgeS000G013082P02AtanH5 q11EdgeS000G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d82b1859565cc60e : q11EdgeS000G013082P02AtanH4 = N3.frac (831031286569564038223271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanH4_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 4 2 = q11EdgeS000G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH4 = N3.frac (831031286569564038223271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d82b1859565cc60e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11690490610391043025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-11690490610391043025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH5) = N3.frac (-11690490610391043025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-11690490610391043025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831031286569564038223271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH5)) = N3.frac (831031286569564038223271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831031286569564038223271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831031286569564038223271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH5)) = q11EdgeS000G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 4 1 q11EdgeS000G013082P02AtanH5 q11EdgeS000G013082P02AtanH4 q11EdgeS000G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a95430e058d2594 : q11EdgeS000G013082P02AtanH3 = N3.frac (565122080167392034163659555457676110532947019679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanH3_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 3 3 = q11EdgeS000G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH3 = N3.frac (565122080167392034163659555457676110532947019679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a95430e058d2594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH4 = N3.frac (831031286569564038223271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d82b1859565cc60e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11690490610391043025 : Int) * (831031286569564038223271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-9715163452582676488812634903423353517234775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH4) = N3.frac (-9715163452582676488812634903423353517234775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-9715163452582676488812634903423353517234775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565122080167392034163659555457676110532947019679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH4)) = N3.frac (565122080167392034163659555457676110532947019679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565122080167392034163659555457676110532947019679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565122080167392034163659555457676110532947019679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH4)) = q11EdgeS000G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 3 2 q11EdgeS000G013082P02AtanH4 q11EdgeS000G013082P02AtanH3 q11EdgeS000G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a186dbc4e1bc0f0 : q11EdgeS000G013082P02AtanH2 = N3.frac (298898855873506686289011353231255089921287442036355278307082180389862133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanH2_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 2 4 = q11EdgeS000G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH2 = N3.frac (298898855873506686289011353231255089921287442036355278307082180389862133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a186dbc4e1bc0f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH3 = N3.frac (565122080167392034163659555457676110532947019679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a95430e058d2594
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11690490610391043025 : Int) * (565122080167392034163659555457676110532947019679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-6606554371921550851302010723714997600243064154917872678930010688975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH3) = N3.frac (-6606554371921550851302010723714997600243064154917872678930010688975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-6606554371921550851302010723714997600243064154917872678930010688975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298898855873506686289011353231255089921287442036355278307082180389862133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH3)) = N3.frac (298898855873506686289011353231255089921287442036355278307082180389862133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298898855873506686289011353231255089921287442036355278307082180389862133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298898855873506686289011353231255089921287442036355278307082180389862133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH3)) = q11EdgeS000G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 2 3 q11EdgeS000G013082P02AtanH3 q11EdgeS000G013082P02AtanH2 q11EdgeS000G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c40eb6d02507a3f9 : q11EdgeS000G013082P02AtanH1 = N3.frac (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanH1_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 1 5 = q11EdgeS000G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH1 = N3.frac (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c40eb6d02507a3f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH2 = N3.frac (298898855873506686289011353231255089921287442036355278307082180389862133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a186dbc4e1bc0f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11690490610391043025 : Int) * (298898855873506686289011353231255089921287442036355278307082180389862133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-698854853609171115320743608619512362213281999029279582580257890869985539954863699564254465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH2) = N3.frac (-698854853609171115320743608619512362213281999029279582580257890869985539954863699564254465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-698854853609171115320743608619512362213281999029279582580257890869985539954863699564254465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH2)) = N3.frac (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH2)) = q11EdgeS000G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 1 4 q11EdgeS000G013082P02AtanH2 q11EdgeS000G013082P02AtanH1 q11EdgeS000G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10d85aa458cc9440 : q11EdgeS000G013082P02AtanH0 = N3.frac (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanH0_exact : hsum (-q11EdgeS000G013082P02AtanDown ^ 2) 0 6 = q11EdgeS000G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge8 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (-11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P02AtanH0 = N3.frac (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10d85aa458cc9440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P02AtanH1 = N3.frac (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c40eb6d02507a3f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11690490610391043025 : Int) * (7528186113678651403732854520752442170884013900990271102768594842922923298385337602354272447231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-88008189075236511463458148446188667056967540171276285748255889121681576975899997170446115969406587820349363113775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH1) = N3.frac (-88008189075236511463458148446188667056967540171276285748255889121681576975899997170446115969406587820349363113775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-88008189075236511463458148446188667056967540171276285748255889121681576975899997170446115969406587820349363113775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH1)) = N3.frac (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P02AtanDown ^ 2)) * q11EdgeS000G013082P02AtanH1)) = q11EdgeS000G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P02AtanDown ^ 2) 0 5 q11EdgeS000G013082P02AtanH1 q11EdgeS000G013082P02AtanH0 q11EdgeS000G013082P02AtanH1_exact hBridge33
theorem q11EdgeS000G013082P02AtanP0_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a017ac4e8e5f95fa : q11EdgeS000G013082P02AtanP1 = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP1_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP1 = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a017ac4e8e5f95fa
  have hBridge2 : q11EdgeS000G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP0 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11690490610391043025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (11690490610391043025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP0 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 0 q11EdgeS000G013082P02AtanP0 q11EdgeS000G013082P02AtanP1 q11EdgeS000G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_150d3dbca7b71949 : q11EdgeS000G013082P02AtanP2 = N3.frac (136667570711641141723889905147401150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP2_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP2 = N3.frac (136667570711641141723889905147401150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_150d3dbca7b71949
  have hBridge2 : q11EdgeS000G013082P02AtanP1 = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a017ac4e8e5f95fa
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11690490610391043025 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (136667570711641141723889905147401150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP1 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (136667570711641141723889905147401150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136667570711641141723889905147401150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (136667570711641141723889905147401150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP1 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 1 q11EdgeS000G013082P02AtanP1 q11EdgeS000G013082P02AtanP2 q11EdgeS000G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c3a4214f50fd488a : q11EdgeS000G013082P02AtanP3 = N3.frac (1597710952149394685283295703573647440560560948078880640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP3_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP3 = N3.frac (1597710952149394685283295703573647440560560948078880640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c3a4214f50fd488a
  have hBridge2 : q11EdgeS000G013082P02AtanP2 = N3.frac (136667570711641141723889905147401150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_150d3dbca7b71949
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136667570711641141723889905147401150625 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1597710952149394685283295703573647440560560948078880640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP2 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (1597710952149394685283295703573647440560560948078880640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597710952149394685283295703573647440560560948078880640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1597710952149394685283295703573647440560560948078880640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP2 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 2 q11EdgeS000G013082P02AtanP2 q11EdgeS000G013082P02AtanP3 q11EdgeS000G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_116e387ddb8c0dd2 : q11EdgeS000G013082P02AtanP4 = N3.frac (18678024884221431609292403162133171781218713305289161117370980455573937890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP4_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP4 = N3.frac (18678024884221431609292403162133171781218713305289161117370980455573937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_116e387ddb8c0dd2
  have hBridge2 : q11EdgeS000G013082P02AtanP3 = N3.frac (1597710952149394685283295703573647440560560948078880640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c3a4214f50fd488a
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1597710952149394685283295703573647440560560948078880640625 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (18678024884221431609292403162133171781218713305289161117370980455573937890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP3 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (18678024884221431609292403162133171781218713305289161117370980455573937890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18678024884221431609292403162133171781218713305289161117370980455573937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (18678024884221431609292403162133171781218713305289161117370980455573937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP3 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 3 q11EdgeS000G013082P02AtanP3 q11EdgeS000G013082P02AtanP4 q11EdgeS000G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_27e7cb678fab3e44 : q11EdgeS000G013082P02AtanP5 = N3.frac (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP5_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP5 = N3.frac (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27e7cb678fab3e44
  have hBridge2 : q11EdgeS000G013082P02AtanP4 = N3.frac (18678024884221431609292403162133171781218713305289161117370980455573937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_116e387ddb8c0dd2
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18678024884221431609292403162133171781218713305289161117370980455573937890625 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP4 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP4 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 4 q11EdgeS000G013082P02AtanP4 q11EdgeS000G013082P02AtanP5 q11EdgeS000G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66dbf89d962afdb6 : q11EdgeS000G013082P02AtanP6 = N3.frac (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanP6_exact : (q11EdgeS000G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P02AtanP6 = N3.frac (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_66dbf89d962afdb6
  have hBridge2 : q11EdgeS000G013082P02AtanP5 = N3.frac (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27e7cb678fab3e44
  have hBridge3 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3419135945 : Int) * (3419135945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (11690490610391043025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P02AtanDown ^ 2) = (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanDown) := pow_two q11EdgeS000G013082P02AtanDown
  have hBridge10 : (q11EdgeS000G013082P02AtanDown ^ 2) = N3.frac (11690490610391043025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218355274529640894740941251297580471719894463197937405214910576965429771315638280315162119140625 : Int) * (11690490610391043025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P02AtanP5 * (q11EdgeS000G013082P02AtanDown ^ 2)) = N3.frac (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P02AtanP5 * (q11EdgeS000G013082P02AtanDown ^ 2)) = q11EdgeS000G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P02AtanDown ^ 2) 5 q11EdgeS000G013082P02AtanP5 q11EdgeS000G013082P02AtanP6 q11EdgeS000G013082P02AtanP5_exact hBridge19
def q11EdgeS000G013082P02AtanSeries : QI := ⟨((5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Rat) / (9009 * 2 ^ 494)), ((5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G013082P02AtanShifted : QI := ⟨((5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Rat) / (9009 * 2 ^ 494)), ((5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G013082P02AtanPositive : QI := ⟨((68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G013082P02AtanValue : QI := ⟨((214179123461 : Rat) / 137438953472), ((856716493845 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1af7e8fb31810087 : q11EdgeS000G013082P02AtanSeries.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5362421102d15ccd : q11EdgeS000G013082P02AtanSeries.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanSeries_exact : atser q11EdgeS000G013082P02AtanRatio = q11EdgeS000G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P02AtanRatio q11EdgeS000G013082P02AtanDown q11EdgeS000G013082P02AtanUp q11EdgeS000G013082P02AtanH0 q11EdgeS000G013082P02AtanP6 q11EdgeS000G013082P02AtanSeries
    q11EdgeS000G013082P02AtanDown_exact q11EdgeS000G013082P02AtanUp_exact q11EdgeS000G013082P02AtanH0_exact q11EdgeS000G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02AtanDown = N3.frac (3419135945) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082P02AtanUp = N3.frac (13676543781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P02AtanH0 = N3.frac (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10d85aa458cc9440
  have hBridge7 : q11EdgeS000G013082P02AtanP6 = N3.frac (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_66dbf89d962afdb6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3419135945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3419135945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3419135945 : Int) * (1706511385192260644370372466189024084265459239611863382519762202182271142650997034609709961048733502104616725467050193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (5834794417662599104975602392185189410982740608089289939602603618333760705574246551122468373846274613771628196492588228005487385 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) = N3.frac (5834794417662599104975602392185189410982740608089289939602603618333760705574246551122468373846274613771628196492588228005487385) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3419135945 : Int) * (2552680286618125353717748308499219078615487815048752290602349748699928443300973640381276017381416780465410400390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) = N3.frac (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat)) = N3.frac (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5834794417662599104975602392185189410982740608089289939602603618333760705574246551122468373846274613771628196492588228005487385 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) - ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat))) = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5834794417662599104975602392185189410982740608089289939602603618333760705574246551122468373846274613771628196492588228005487385 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8727960924068934885412192626052628956123995222142700884199579727241642359418253427325124335995246889115458529152427978515625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (5731239819220191710004569880815150184188478023612678255957193544617272276506951184865210779727325868940526098250129148689135164706894191340692214119805 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) + ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat))) = N3.frac (5731239819220191710004569880815150184188478023612678255957193544617272276506951184865210779727325868940526098250129148689135164706894191340692214119805) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13676543781 : Int) * 274877906944 - (3419135945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G013082P02AtanUp - q11EdgeS000G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((5731239819220191710004569880815150184188478023612678255957193544617272276506951184865210779727325868940526098250129148689135164706894191340692214119805 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) + ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P02AtanUp - q11EdgeS000G013082P02AtanDown)) = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P02AtanSeries.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1af7e8fb31810087
  have hBridge52 : q11EdgeS000G013082P02AtanSeries.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5362421102d15ccd
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) - ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat))) = q11EdgeS000G013082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanH0) + ((q11EdgeS000G013082P02AtanDown * q11EdgeS000G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P02AtanUp - q11EdgeS000G013082P02AtanDown)) = q11EdgeS000G013082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec812885dc41fa0c : q11EdgeS000G013082P02AtanShifted.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86e1dd89aaa5e0ce : q11EdgeS000G013082P02AtanShifted.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanShifted_exact : atanS q11EdgeS000G013082P02AtanReduced = q11EdgeS000G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P02AtanReduced q11EdgeS000G013082P02AtanRatio q11EdgeS000G013082P02AtanIndex q11EdgeS000G013082P02AtanSeries q11EdgeS000G013082P02AtanShifted
    q11EdgeS000G013082P02AtanIndex_exact q11EdgeS000G013082P02AtanRatio_exact q11EdgeS000G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02AtanSeries.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1af7e8fb31810087
  have hBridge5 : q11EdgeS000G013082P02AtanSeries.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5362421102d15ccd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P02AtanSeries.lo) = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P02AtanSeries.hi) = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P02AtanShifted.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec812885dc41fa0c
  have hBridge17 : q11EdgeS000G013082P02AtanShifted.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86e1dd89aaa5e0ce
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P02AtanSeries.lo) = q11EdgeS000G013082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P02AtanSeries.hi) = q11EdgeS000G013082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_51eaeaae6bcc3239 : q11EdgeS000G013082P02AtanPositive.lo = N3.frac (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06b6b9b066696ca1 : q11EdgeS000G013082P02AtanPositive.hi = N3.frac (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P02AtanPositive_exact : atanP q11EdgeS000G013082P02AtanMagnitude = q11EdgeS000G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P02AtanMagnitude q11EdgeS000G013082P02AtanReduced q11EdgeS000G013082P02AtanShifted q11EdgeS000G013082P02AtanPositive
    q11EdgeS000G013082P02AtanReduced_exact q11EdgeS000G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02AtanMagnitude = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (23829128564244599581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23532724131744599580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P02AtanShifted.lo = N3.frac (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec812885dc41fa0c
  have hBridge24 : q11EdgeS000G013082P02AtanShifted.hi = N3.frac (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86e1dd89aaa5e0ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (5731239819639269474304033719340517108045312126012163377136844642542132769589727463048481300767047800196865039826891360346789692515099837809312338017661 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P02AtanShifted.hi) = N3.frac (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (5731239819220191710004557783861309424644726842313698547013460356759894386723525684247708822811015715241275825627799459276946850681372786075513991463555 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P02AtanShifted.lo) = N3.frac (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P02AtanPositive.lo = N3.frac (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51eaeaae6bcc3239
  have hBridge46 : q11EdgeS000G013082P02AtanPositive.hi = N3.frac (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06b6b9b066696ca1
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P02AtanShifted.hi) = q11EdgeS000G013082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P02AtanShifted.lo) = q11EdgeS000G013082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P02AtanValue_exact : atanI q11EdgeS000G013082P02AtanArgument = q11EdgeS000G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P02AtanArgument q11EdgeS000G013082P02AtanMagnitude q11EdgeS000G013082P02AtanPositive q11EdgeS000G013082P02AtanValue
    q11EdgeS000G013082P02AtanMagnitude_exact q11EdgeS000G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02AtanArgument = N3.frac (23829128564244599581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (23829128564244599581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23829128564244599581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P02AtanPositive.lo = N3.frac (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51eaeaae6bcc3239
  have hBridge10 : q11EdgeS000G013082P02AtanPositive.hi = N3.frac (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06b6b9b066696ca1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713432987688 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1412474477214840230659974200970960029166741753239329576996042433151893162504147966964308808609600214652391052352602197171918826482834469513121442971384978296052645888 rfl
  have hInt13 : (68479696822857976874098895635743444888210245448051504283605227762792315797680110853287740189061587518097094132671930107114112214145806135526912740355878448913946508563 : Int) * 1099511627776 < ((1713432987688 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42531014100592619163897540554039407546597509289368053388769809206324628704725959020010437570295085985627110232761073217929785568665147034118703862628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P02AtanPositive.lo) = N3.frac (1713432987688) 1099511627776 := root129_rdn_cert (1713432987688 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713432987690 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1412474718797991969912741569030586315015572006700940051503574128729541029032665458377161809160276705546854652979073574738537795499723930018774740266226466087675887615 rfl
  have hInt17 : (68479696822897943244357549305999807747030775606407784838346096622163967670591730655880643244980153832618339211440603995599740033093664461231209099031495713915015791341 : Int) * 1099511627776 ≤ (1713432987690 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42531013859009467424644773185979781260748679035906442914262277510746980838197441528597584569744409494732646632134601840363166599648257573613050565333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G013082P02AtanPositive.hi) = N3.frac (1713432987690) 1099511627776 := root129_rup_cert (1713432987690 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P02AtanValue.lo = N3.frac (214179123461) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G013082P02AtanValue.hi = N3.frac (856716493845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713432987688 : Int) * 137438953472 = (214179123461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P02AtanPositive.lo) = q11EdgeS000G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713432987690 : Int) * 549755813888 = (856716493845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P02AtanPositive.hi) = q11EdgeS000G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P02 : EV := ⟨⟨((-703071696497 : Rat) / 1099511627776), ((-351535848247 : Rat) / 549755813888)⟩, ⟨((709350165893 : Rat) / 1099511627776), ((354675082947 : Rat) / 549755813888)⟩, ⟨((214179123461 : Rat) / 137438953472), ((856716493845 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G013082P02AtU_exact : edge q11EdgeS000G013082P02U q11EdgeS000G013082Y = q11EdgeS000G013082P02 := by
  refine q11Edge082_exact q11EdgeS000G013082P02U q11EdgeS000G013082Y q11EdgeS000G013082P02LogArgument q11EdgeS000G013082P02AtanArgument q11EdgeS000G013082P02LogValue q11EdgeS000G013082P02AtanValue q11EdgeS000G013082P02
    q11EdgeS000G013082P02LogArgument_exact q11EdgeS000G013082P02AtanArgument_exact q11EdgeS000G013082P02LogValue_exact q11EdgeS000G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P02U = N3.frac (23829128564244599581) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (23829128564244599581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23829128564244599581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P02LogValue.lo = N3.frac (709350165893) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G013082P02LogValue.hi = N3.frac (354675082947) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (709350165893 : Int) * (1099511627776 : Int) = (709350165893 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) = N3.frac (709350165893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (354675082947 : Int) * (549755813888 : Int) = (354675082947 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) = N3.frac (354675082947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P02AtanValue.lo = N3.frac (214179123461) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G013082P02AtanValue.hi = N3.frac (856716493845) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((709350165893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390161461883 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390161461883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23829128564244599581 : Int) * (-390161461883 : Int) * (13745368976461646451672350720000 : Int) = (-9297207636023625856110929271023 : Int) * 12501340258005845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9297207636023625856110929271023) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10738569512860661290369024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (214179123461 : Int) * (10738569512860661290369024 : Int) = (396772759642532130515625 : Int) * 2500268051601169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.lo) = N3.frac (396772759642532130515625) (10738569512860661290369024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10738569512860661290369024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9297207636023625856110929271023 : Int) * 10738569512860661290369024 + (396772759642532130515625 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (-8789338503681184729050929271023 : Int) * 13745368976461646451672350720000 * 10738569512860661290369024 := rfl
  have hBridge57 : ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.lo)) = N3.frac (-8789338503681184729050929271023) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((354675082947 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195080730941 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195080730941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23829128564244599581 : Int) * (-195080730941 : Int) * (6872684488230823225836175360000 : Int) = (-4648603817999898363773342335721 : Int) * 12501340258005845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4648603817999898363773342335721) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (856716493845 : Int) * (42954278051442645161476096 : Int) = (1587091038571981049765625 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.hi) = N3.frac (1587091038571981049765625) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4648603817999898363773342335721 : Int) * 42954278051442645161476096 + (1587091038571981049765625 : Int) * 6872684488230823225836175360000) * (6872684488230823225836175360000 : Int) = (-4394669251828381395810842335721 : Int) * 6872684488230823225836175360000 * 42954278051442645161476096 := rfl
  have hBridge77 : ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.hi)) = N3.frac (-4394669251828381395810842335721) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-703071696497 : Int) * 13745368976461646451672350720000 ≤ (-8789338503681184729050929271023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350641448159185110435629105152 rfl
  have hInt80 : (-8789338503681184729050929271023 : Int) * 1099511627776 < ((-703071696497 : Int)+1) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394727528302461341236721614847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.lo))) = N3.frac (-703071696497) 1099511627776 := root129_rdn_cert (-703071696497 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6872684488230823225836175360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-703071696494 : Int)-1) * 6872684488230823225836175360000 < (-4394669251828381395810842335721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356053835754121359226782613503 rfl
  have hInt84 : (-4394669251828381395810842335721 : Int) * 1099511627776 ≤ (-703071696494 : Int) * 6872684488230823225836175360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6516630652476701866609392746496 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.hi))) = N3.frac (-703071696494) 1099511627776 := root129_rup_cert (-703071696494 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P02.g.lo = N3.frac (-703071696497) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-703071696497 : Int) * 1099511627776 = (-703071696497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.lo))) = q11EdgeS000G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P02.g.hi = N3.frac (-351535848247) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-703071696494 : Int) * 549755813888 = (-351535848247 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P02AtanValue.hi))) = q11EdgeS000G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P02.l.lo = N3.frac (709350165893) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (709350165893 : Int) * 1099511627776 = (709350165893 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.lo) = q11EdgeS000G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P02.l.hi = N3.frac (354675082947) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (354675082947 : Int) * 549755813888 = (354675082947 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P02LogValue.hi) = q11EdgeS000G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P02.a.lo = N3.frac (214179123461) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214179123461 : Int) * 137438953472 = (214179123461 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G013082P02AtanValue.lo = q11EdgeS000G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P02.a.hi = N3.frac (856716493845) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856716493845 : Int) * 549755813888 = (856716493845 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G013082P02AtanValue.hi = q11EdgeS000G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P02_exact : edge (q11EdgeS000G013082X - pinnedEdge 2) q11EdgeS000G013082Y = q11EdgeS000G013082P02 := by
  rw [q11EdgeS000G013082P02U_exact]
  exact q11EdgeS000G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
